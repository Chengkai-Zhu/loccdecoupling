import Decoupling.LOCC.SignCorrectionNode
import Decoupling.LOCC.SignCorrectionState

/-!
# The adaptive sign-correction loop tree and its closed form

This module formalizes the adaptive tree of the sign-correction loop (issues
#39–#41, hSim design task T4):

* `overflowState`, the fixed product state `σ_A ⊗ σ_B` output by an overflow
  leaf;
* `loopTree`, the genuine `MultiRoundLOCC` tree defined by the same
  well-founded recursion as `om`, with the zero-angle skip, the zero-cost
  conversion followed by the addressed reset stage, the two overflow leaves
  (replacer channels) and the high-angle node followed by the tail child at
  stage `0` (the child `(st.teleport ht).advance gs`);
* `loopTree_maxBellCost`, showing that every internal cost label is zero and
  the Bell reserve is part of the stock;
* `loopTree_closedForm`, the exact closed form for arbitrary matrices `X` with
  a finite reference register: the tree acts as `(1 - om st)` times the ideal
  unitary conjugation plus `om st` times the overflow replacement;
* `loopTree_error_le`, the state-level corollary that the tree on the ideal
  stock is within `2 · om` of the ideal unitary conjugation.

The proof of the closed form is one induction (`loopTree.induct`); its node
evaluations are `conversionNode_map`, `addressedStage_branch` on the two parity
classes, `highAngleNode_map` and the two replacer leaves.
-/

open scoped BigOperators ComplexOrder MatrixOrder Matrix

open QIT

namespace Decoupling.LOCC

noncomputable section

/-- The fixed product state output by an overflow leaf:
`σ_A ⊗ σ_B = (𝕀_a / |a|) ⊗ (𝕀_b / |b|)`. -/
def overflowState (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b] : State (a × b) :=
  (State.maximallyMixed a).prod (State.maximallyMixed b)

/-- The configuration with the angle of the alive pair `q` replaced by `θ`,
written as a transparent structure literal so that its index fields reduce. -/
private abbrev angleCfg {m : ℕ} (c : SlotCfg m) (q : Fin c.k) (θ : ℝ) : SlotCfg m :=
  { tele := c.tele, k := c.k, ang := Function.update c.ang q θ, pos := c.pos,
    hpos := c.hpos, hfit := c.hfit }

private theorem angleCfg_eq_withAngle {m : ℕ} (c : SlotCfg m) (q : Fin c.k) (θ : ℝ) :
    angleCfg c q θ = c.withAngle q θ := rfl

/-! ## Helper lemmas for the tree branches -/

private theorem hinv_tail {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {m : ℕ} {st : LoopState a b m} {g : Gate a b}
    {gs : List (Gate a b)} (h : st.gates = g :: gs)
    (hinv : ∀ g' ∈ st.gates, (g'.2.1).IsHermitian ∧ g'.2.1 * g'.2.1 = 1 ∧
      (g'.2.2).IsHermitian ∧ g'.2.2 * g'.2.2 = 1) :
    ∀ g' ∈ gs, (g'.2.1).IsHermitian ∧ g'.2.1 * g'.2.1 = 1 ∧
      (g'.2.2).IsHermitian ∧ g'.2.2 * g'.2.2 = 1 := by
  intro g' hg'
  exact hinv g' (by rw [h]; exact List.mem_cons_of_mem g hg')

private theorem hinv_double {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {m : ℕ} {st : LoopState a b m} {g : Gate a b} {gs : List (Gate a b)}
    (hg : st.gates = g :: gs)
    (hinv : ∀ g' ∈ st.gates, (g'.2.1).IsHermitian ∧ g'.2.1 * g'.2.1 = 1 ∧
      (g'.2.2).IsHermitian ∧ g'.2.2 * g'.2.2 = 1) :
    ∀ g' ∈ g :: gs, (g'.2.1).IsHermitian ∧ g'.2.1 * g'.2.1 = 1 ∧
      (g'.2.2).IsHermitian ∧ g'.2.2 * g'.2.2 = 1 := by
  intro g' hg'
  exact hinv g' (by rw [hg]; exact hg')

private def terminalLeaf {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (m : ℕ) : MultiRoundLOCC (a × Slot m) (b × Slot m) a b :=
  .terminal (Channel.traceOutRight a (Slot m)) (Channel.traceOutRight b (Slot m))

private def overflowLeaf {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b] (m : ℕ) :
    MultiRoundLOCC (a × Slot m) (b × Slot m) a b :=
  .terminal (Channel.replacer (a := a × Slot m) (State.maximallyMixed a))
    (Channel.replacer (a := b × Slot m) (State.maximallyMixed b))

private def weakStageTree {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {m' : ℕ} (c : SlotCfg (m' + 1)) (q : Fin c.k) (g : Gate a b) (θ : ℝ)
    (hA : (g.2.1).IsHermitian) (hA2 : g.2.1 * g.2.1 = 1)
    (hB : (g.2.2).IsHermitian) (hB2 : g.2.2 * g.2.2 = 1)
    (hh : 1 ≤ groupOf θ) (hθ : |θ| ≤ (1 / 2 : ℝ) ^ groupOf θ)
    (hang : c.ang q = (1 / 2 : ℝ) ^ groupOf θ)
    (childSucc childFail : MultiRoundLOCC (a × Slot (m' + 1)) (b × Slot (m' + 1)) a b) :
    MultiRoundLOCC (a × Slot (m' + 1)) (b × Slot (m' + 1)) a b :=
  (conversionNode c q hh θ hθ hang).seq'
    (.alice (addressedResetXInstrument c q g.2.1 hA hA2) (fun _ => 0)
      (fun mn1 =>
        .bob (addressedResetXInstrument c q g.2.2 hB hB2) (fun _ => 0)
          (fun mn2 => if outcomeParity mn1 mn2 = 0 then childSucc else childFail)))

/-- The adaptive sign-correction tree. Its recursion mirrors `om`: terminal at
the empty gate list, zero-angle skip, conversion followed by the addressed
reset stage (with the two outcome parities passing to the tail or the doubled
stage), two replacer leaves, and the high-angle node followed by the tail
child at stage `0`. -/
def loopTree {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b] {m : ℕ} (st : LoopState a b m)
    (hinv : ∀ g ∈ st.gates, (g.2.1).IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
      (g.2.2).IsHermitian ∧ g.2.2 * g.2.2 = 1) :
    MultiRoundLOCC (a × Slot m) (b × Slot m) a b :=
  match _hg : st.gates with
  | [] => terminalLeaf (a := a) (b := b) m
  | g :: gs =>
    if h0 : st.theta = 0 then
      loopTree ⟨gs, 0, st.cfg⟩ (hinv_tail (gs := gs) _hg hinv)
    else if hle : |st.theta| ≤ 1 / 2 then
      match m with
      | 0 => overflowLeaf (a := a) (b := b) 0
      | m' + 1 =>
        match hq : (st.cfg : SlotCfg (m' + 1)).findGroup (groupOf st.theta) with
        | none => overflowLeaf (a := a) (b := b) (m' + 1)
        | some q =>
          weakStageTree (m' := m') (c := st.cfg) (q := q) (g := g) (θ := st.theta)
            (hinv g (by rw [_hg]; exact List.mem_cons_self)).1
            (hinv g (by rw [_hg]; exact List.mem_cons_self)).2.1
            (hinv g (by rw [_hg]; exact List.mem_cons_self)).2.2.1
            (hinv g (by rw [_hg]; exact List.mem_cons_self)).2.2.2
            (by
              apply groupOf_pos
              · exact abs_pos.mpr h0
              · exact hle)
            ((groupOf_spec (abs_pos.mpr h0) (hle.trans (by norm_num))).2)
            (SlotCfg.findGroup_some hq)
            (loopTree ⟨gs, 0, st.cfg.consume q⟩ (hinv_tail (gs := gs) _hg hinv))
            (loopTree ⟨g :: gs, st.stage + 1, st.cfg.consume q⟩ (hinv_double _hg hinv))
    else
      match m with
      | 0 => overflowLeaf (a := a) (b := b) 0
      | 1 => overflowLeaf (a := a) (b := b) 1
      | m' + 2 =>
        if ht : st.cfg.tele = st.cfg.tele - 1 + 1 then
          (highAngleNode (m' := m') st.cfg st.theta g.2.1 g.2.2
              (hinv g (by rw [_hg]; exact List.mem_cons_self)).1
              (hinv g (by rw [_hg]; exact List.mem_cons_self)).2.1
              (hinv g (by rw [_hg]; exact List.mem_cons_self)).2.2.1
              (hinv g (by rw [_hg]; exact List.mem_cons_self)).2.2.2).seq'
            (loopTree ⟨gs, 0, st.cfg.teleport ht⟩ (hinv_tail (gs := gs) _hg hinv))
        else overflowLeaf (a := a) (b := b) (m' + 2)
termination_by st.measure
decreasing_by
  · apply Prod.Lex.left
    simp [_hg]
  · apply Prod.Lex.left
    simp [_hg]
  · have hne : st.theta ≠ 0 := by assumption
    have hle0 : |st.theta| ≤ 1 / 2 := by assumption
    have htheta : st.theta = (2 : ℝ) ^ st.stage * g.1 := by
      simp [LoopState.theta, _hg, correctionAngle]
    have hpos : 0 < |g.1| := by
      have : 0 < |st.theta| := abs_pos.2 hne
      rw [htheta, abs_mul, abs_of_pos (pow_pos (by norm_num) _)] at this
      nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) st.stage]
    have hle' : (2 : ℝ) ^ st.stage * |g.1| ≤ 1 / 2 := by
      rw [htheta, abs_mul, abs_of_pos (pow_pos (by norm_num) st.stage)] at hle0
      exact hle0
    have hstage : st.stage ≤ groupOf g.1 := groupOf_le_of_abs_le_half hpos hle'
    simp only [wfParam, LoopState.measure, _hg]
    apply Prod.Lex.right
    simp
    omega
  · apply Prod.Lex.left
    simp [_hg]


/-! ## Equation lemmas for the tree branches -/

private theorem loopTree_eq_nil {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Nonempty a] [Nonempty b] {m : ℕ} (st : LoopState a b m)
    (hinv : ∀ g ∈ st.gates, (g.2.1).IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
      (g.2.2).IsHermitian ∧ g.2.2 * g.2.2 = 1) (hg : st.gates = []) :
    loopTree st hinv = terminalLeaf (a := a) (b := b) m := by
  rcases st with ⟨gates, stage, cfg⟩
  cases hg
  rw [loopTree.eq_def]

private theorem loopTree_eq_zero_angle {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Nonempty a] [Nonempty b] {m : ℕ} (st : LoopState a b m)
    (hinv : ∀ g ∈ st.gates, (g.2.1).IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
      (g.2.2).IsHermitian ∧ g.2.2 * g.2.2 = 1) {g : Gate a b} {gs : List (Gate a b)}
    (hg : st.gates = g :: gs) (h0 : st.theta = 0) :
    loopTree st hinv = loopTree ⟨gs, 0, st.cfg⟩ (hinv_tail (gs := gs) hg hinv) := by
  rcases st with ⟨gates, stage, cfg⟩
  cases hg
  rw [loopTree.eq_def]
  simp only [h0, dite_true]

private theorem loopTree_eq_weak_zero {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Nonempty a] [Nonempty b] (st : LoopState a b 0)
    (hinv : ∀ g ∈ st.gates, (g.2.1).IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
      (g.2.2).IsHermitian ∧ g.2.2 * g.2.2 = 1) {g : Gate a b} {gs : List (Gate a b)}
    (hg : st.gates = g :: gs) (hne : st.theta ≠ 0) (hle : |st.theta| ≤ 1 / 2) :
    loopTree st hinv = overflowLeaf (a := a) (b := b) 0 := by
  rcases st with ⟨gates, stage, cfg⟩
  cases hg
  rw [loopTree.eq_def]
  dsimp only
  rw [dite_eq_right hne, dite_eq_left hle]

private theorem loopTree_eq_weak_none {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Nonempty a] [Nonempty b] {m' : ℕ}
    (st : LoopState a b (m' + 1))
    (hinv : ∀ g ∈ st.gates, (g.2.1).IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
      (g.2.2).IsHermitian ∧ g.2.2 * g.2.2 = 1) {g : Gate a b} {gs : List (Gate a b)}
    (hg : st.gates = g :: gs) (hne : st.theta ≠ 0) (hle : |st.theta| ≤ 1 / 2)
    (hq : st.cfg.findGroup (groupOf st.theta) = none) :
    loopTree st hinv = overflowLeaf (a := a) (b := b) (m' + 1) := by
  rcases st with ⟨gates, stage, cfg⟩
  cases hg
  rw [loopTree.eq_def]
  dsimp only
  rw [dite_eq_right hne, dite_eq_left hle]
  dsimp only at hq
  split
  · rfl
  · rename_i q' hsome
    rw [hq] at hsome
    cases hsome

private theorem loopTree_eq_weak_some {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Nonempty a] [Nonempty b] {m' : ℕ}
    (st : LoopState a b (m' + 1))
    (hinv : ∀ g ∈ st.gates, (g.2.1).IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
      (g.2.2).IsHermitian ∧ g.2.2 * g.2.2 = 1) {g : Gate a b} {gs : List (Gate a b)}
    (hg : st.gates = g :: gs) (hne : st.theta ≠ 0) (hle : |st.theta| ≤ 1 / 2)
    {q : Fin st.cfg.k} (hq : st.cfg.findGroup (groupOf st.theta) = some q) :
    loopTree st hinv =
      weakStageTree (m' := m') st.cfg q g st.theta
        (hinv g (by rw [hg]; exact List.mem_cons_self)).1
        (hinv g (by rw [hg]; exact List.mem_cons_self)).2.1
        (hinv g (by rw [hg]; exact List.mem_cons_self)).2.2.1
        (hinv g (by rw [hg]; exact List.mem_cons_self)).2.2.2
        (by
          apply groupOf_pos
          · exact abs_pos.mpr hne
          · exact hle)
        ((groupOf_spec (abs_pos.mpr hne) (hle.trans (by norm_num))).2)
        (SlotCfg.findGroup_some hq)
        (loopTree ⟨gs, 0, st.cfg.consume q⟩ (hinv_tail (gs := gs) hg hinv))
        (loopTree ⟨g :: gs, st.stage + 1, st.cfg.consume q⟩ (hinv_double hg hinv)) := by
  rcases st with ⟨gates, stage, cfg⟩
  cases hg
  rw [loopTree.eq_def]
  dsimp only
  rw [dite_eq_right hne, dite_eq_left hle]
  dsimp only at hq
  split
  · rename_i hnone
    rw [hq] at hnone
    cases hnone
  · rename_i q' heq
    have hqeq : q' = q := Option.some.inj (heq.symm.trans hq)
    subst hqeq
    rfl

private theorem loopTree_eq_high_zero {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Nonempty a] [Nonempty b] (st : LoopState a b 0)
    (hinv : ∀ g ∈ st.gates, (g.2.1).IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
      (g.2.2).IsHermitian ∧ g.2.2 * g.2.2 = 1) {g : Gate a b} {gs : List (Gate a b)}
    (hg : st.gates = g :: gs) (hne : st.theta ≠ 0) (hnotle : ¬ |st.theta| ≤ 1 / 2) :
    loopTree st hinv = overflowLeaf (a := a) (b := b) 0 := by
  rcases st with ⟨gates, stage, cfg⟩
  cases hg
  rw [loopTree.eq_def]
  dsimp only
  rw [dite_eq_right hne, dite_eq_right hnotle]

private theorem loopTree_eq_high_one {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Nonempty a] [Nonempty b] (st : LoopState a b 1)
    (hinv : ∀ g ∈ st.gates, (g.2.1).IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
      (g.2.2).IsHermitian ∧ g.2.2 * g.2.2 = 1) {g : Gate a b} {gs : List (Gate a b)}
    (hg : st.gates = g :: gs) (hne : st.theta ≠ 0) (hnotle : ¬ |st.theta| ≤ 1 / 2) :
    loopTree st hinv = overflowLeaf (a := a) (b := b) 1 := by
  rcases st with ⟨gates, stage, cfg⟩
  cases hg
  rw [loopTree.eq_def]
  dsimp only
  rw [dite_eq_right hne, dite_eq_right hnotle]

private theorem loopTree_eq_high_no_tele {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Nonempty a] [Nonempty b] {m' : ℕ}
    (st : LoopState a b (m' + 2))
    (hinv : ∀ g ∈ st.gates, (g.2.1).IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
      (g.2.2).IsHermitian ∧ g.2.2 * g.2.2 = 1) {g : Gate a b} {gs : List (Gate a b)}
    (hg : st.gates = g :: gs) (hne : st.theta ≠ 0) (hnotle : ¬ |st.theta| ≤ 1 / 2)
    (hf : ¬ st.cfg.tele = st.cfg.tele - 1 + 1) :
    loopTree st hinv = overflowLeaf (a := a) (b := b) (m' + 2) := by
  rcases st with ⟨gates, stage, cfg⟩
  cases hg
  rw [loopTree.eq_def]
  dsimp only
  rw [dite_eq_right hne, dite_eq_right hnotle, dite_eq_right hf]

private theorem loopTree_eq_high_angle {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Nonempty a] [Nonempty b] {m' : ℕ}
    (st : LoopState a b (m' + 2))
    (hinv : ∀ g ∈ st.gates, (g.2.1).IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
      (g.2.2).IsHermitian ∧ g.2.2 * g.2.2 = 1) {g : Gate a b} {gs : List (Gate a b)}
    (hg : st.gates = g :: gs) (hne : st.theta ≠ 0) (hnotle : ¬ |st.theta| ≤ 1 / 2)
    (ht : st.cfg.tele = st.cfg.tele - 1 + 1) :
    loopTree st hinv =
      (highAngleNode (m' := m') st.cfg st.theta g.2.1 g.2.2
        (hinv g (by rw [hg]; exact List.mem_cons_self)).1
        (hinv g (by rw [hg]; exact List.mem_cons_self)).2.1
        (hinv g (by rw [hg]; exact List.mem_cons_self)).2.2.1
        (hinv g (by rw [hg]; exact List.mem_cons_self)).2.2.2).seq'
        (loopTree ⟨gs, 0, st.cfg.teleport ht⟩ (hinv_tail (gs := gs) hg hinv)) := by
  rcases st with ⟨gates, stage, cfg⟩
  cases hg
  rw [loopTree.eq_def]
  dsimp only
  rw [dite_eq_right hne, dite_eq_right hnotle, dite_eq_left ht]

/-! ## Bell-cost calculation -/

private theorem maxBellCost_terminal {a b c d : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (A : Channel a c) (B : Channel b d) :
    (MultiRoundLOCC.terminal A B).maxBellCost = 0 := rfl

private theorem maxBellCost_alice {a b c d a' outcome : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    [Fintype a'] [DecidableEq a'] [Fintype outcome]
    (M : FiniteInstrument a a' outcome) (cost : outcome → ℕ)
    (next : outcome → MultiRoundLOCC a' b c d) :
    (MultiRoundLOCC.alice M cost next).maxBellCost =
      Finset.univ.sup (fun r => cost r + (next r).maxBellCost) := rfl

private theorem maxBellCost_bob {a b c d b' outcome : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    [Fintype b'] [DecidableEq b'] [Fintype outcome]
    (M : FiniteInstrument b b' outcome) (cost : outcome → ℕ)
    (next : outcome → MultiRoundLOCC a b' c d) :
    (MultiRoundLOCC.bob M cost next).maxBellCost =
      Finset.univ.sup (fun r => cost r + (next r).maxBellCost) := rfl

private theorem maxBellCost_overflowLeaf {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Nonempty a] [Nonempty b] (m : ℕ) :
    (overflowLeaf (a := a) (b := b) m).maxBellCost = 0 :=
  maxBellCost_terminal _ _

private theorem weakStageTree_maxBellCost {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {m' : ℕ} (c : SlotCfg (m' + 1)) (q : Fin c.k)
    (g : Gate a b) (θ : ℝ)
    (hA : (g.2.1).IsHermitian) (hA2 : g.2.1 * g.2.1 = 1)
    (hB : (g.2.2).IsHermitian) (hB2 : g.2.2 * g.2.2 = 1)
    (hh : 1 ≤ groupOf θ) (hθ : |θ| ≤ (1 / 2 : ℝ) ^ groupOf θ)
    (hang : c.ang q = (1 / 2 : ℝ) ^ groupOf θ)
    (childSucc childFail : MultiRoundLOCC (a × Slot (m' + 1)) (b × Slot (m' + 1)) a b)
    (hsucc : childSucc.maxBellCost = 0) (hfail : childFail.maxBellCost = 0) :
    (weakStageTree (a := a) (b := b) (m' := m') c q g θ hA hA2 hB hB2 hh hθ hang
      childSucc childFail).maxBellCost = 0 := by
  unfold weakStageTree
  have hconv : (conversionNode (a := a) (b := b) c q hh θ hθ hang).maxBellCost = 0 :=
    conversionNode_maxBellCost c q hh θ hθ hang
  have hnode : (MultiRoundLOCC.alice
      (addressedResetXInstrument c q g.2.1 hA hA2) (fun _ => 0)
      (fun mn1 => MultiRoundLOCC.bob
        (addressedResetXInstrument c q g.2.2 hB hB2) (fun _ => 0)
        (fun mn2 => if outcomeParity mn1 mn2 = 0 then childSucc else childFail))).maxBellCost = 0 := by
    rw [maxBellCost_alice]
    apply le_antisymm _ (Nat.zero_le _)
    rw [Finset.sup_le_iff]
    intro mn1 _
    simp only [zero_add]
    rw [maxBellCost_bob]
    rw [Finset.sup_le_iff]
    intro mn2 _
    simp only [zero_add]
    by_cases h : outcomeParity mn1 mn2 = 0
    · simp [h, hsucc]
    · simp [h, hfail]
  have hle := MultiRoundLOCC.seq'_maxBellCost_le
    (conversionNode (a := a) (b := b) c q hh θ hθ hang)
    (MultiRoundLOCC.alice
      (addressedResetXInstrument c q g.2.1 hA hA2) (fun _ => 0)
      (fun mn1 => MultiRoundLOCC.bob
        (addressedResetXInstrument c q g.2.2 hB hB2) (fun _ => 0)
        (fun mn2 => if outcomeParity mn1 mn2 = 0 then childSucc else childFail)))
  rw [hconv, hnode] at hle
  omega

/-- **M6**: every internal cost label is zero; the Bell reserve is part of the stock. -/
theorem loopTree_maxBellCost {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b] {m : ℕ} (st : LoopState a b m)
    (hinv : ∀ g ∈ st.gates, (g.2.1).IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
      (g.2.2).IsHermitian ∧ g.2.2 * g.2.2 = 1) :
    (loopTree st hinv).maxBellCost = 0 := by
  refine loopTree.induct (a := a) (b := b)
    (motive := fun (m : ℕ) (st : LoopState a b m)
      (hinv : ∀ g ∈ st.gates, (g.2.1).IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
        (g.2.2).IsHermitian ∧ g.2.2 * g.2.2 = 1) => (loopTree st hinv).maxBellCost = 0)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ m st hinv
  · intro m st hinv hg
    rw [loopTree_eq_nil st hinv hg]
    exact maxBellCost_terminal _ _
  · intro m st hinv g gs hg h0 ih
    rw [loopTree_eq_zero_angle st hinv hg h0]
    exact ih
  · intro g gs st hmem hinv hg hne hle
    rw [loopTree_eq_weak_zero st hinv hg hne hle]
    exact maxBellCost_overflowLeaf 0
  · intro g gs m' st hmem hinv hg hne hle hq
    simp only [wfParam] at hq
    rw [loopTree_eq_weak_none st hinv hg hne hle hq]
    exact maxBellCost_overflowLeaf (m' + 1)
  · intro g gs m' st hmem hinv hg hne hle q hq ih1 ih2
    simp only [wfParam] at hq ih1 ih2
    rw [loopTree_eq_weak_some st hinv hg hne hle hq]
    exact weakStageTree_maxBellCost _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2
  · intro g gs st hmem hinv hg hne hnotle
    rw [loopTree_eq_high_zero st hinv hg hne hnotle]
    exact maxBellCost_overflowLeaf 0
  · intro g gs st hmem hinv hg hne hnotle
    rw [loopTree_eq_high_one st hinv hg hne hnotle]
    exact maxBellCost_overflowLeaf 1
  · intro g gs m' st hmem hinv hg hne hnotle h ih
    simp only [wfParam] at h ih
    rw [loopTree_eq_high_angle st hinv hg hne hnotle h]
    refine le_antisymm ?_ (Nat.zero_le _)
    refine le_trans (MultiRoundLOCC.seq'_maxBellCost_le _ _) ?_
    rw [highAngleNode_maxBellCost, ih]
  · intro g gs m' st hmem hinv hg hne hnotle hnf
    simp only [wfParam] at hnf
    rw [loopTree_eq_high_no_tele st hinv hg hne hnotle hnf]
    exact maxBellCost_overflowLeaf (m' + 2)

/-! ## Nonnegativity of the overflow weight -/

private theorem om_nonneg {a b : Type} {m : ℕ} (st : LoopState a b m) : 0 ≤ om st := by
  apply om.induct (fun _ st => 0 ≤ om st)
  · intro m st hg
    rcases st with ⟨gates, stage, cfg⟩
    subst hg
    rw [om_nil]
  · intro m st g gs hg h0 ih
    rw [om_zero_angle st h0 hg]
    exact ih
  · intro m st g gs hg hne hle q hq ih1 ih2
    rw [om_stage st hne hle hg hq]
    linarith
  · intro m st g gs hg hne hle hq
    rw [om_overflow_weak st hne hle hg hq]
    norm_num
  · intro g gs st hne hnotle hg
    have ht : st.cfg.tele = 0 := by
      have := st.cfg.hfit
      omega
    rw [om_overflow_tele st (not_le.1 hnotle) hg ht]
    norm_num
  · intro g gs st hne hnotle hg
    have ht : st.cfg.tele = 0 := by
      have := st.cfg.hfit
      omega
    rw [om_overflow_tele st (not_le.1 hnotle) hg ht]
    norm_num
  · intro g gs m' st hne hnotle hg ht ih
    change st.cfg.tele = st.cfg.tele - 1 + 1 at ht
    rw [om_highAngle st (not_le.1 hnotle) hg ht]
    exact ih
  · intro g gs m' st hne hnotle hg hf
    have ht : st.cfg.tele = 0 := by
      cases htel : st.cfg.tele with
      | zero => rfl
      | succ t =>
        exfalso
        apply hf
        rw [htel]
        rfl
    rw [om_overflow_tele st (not_le.1 hnotle) hg ht]
    norm_num

/-! ## Matrix and layout helpers -/

private theorem kron_add_right_t4 {α β γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    (Φ : MatrixMap α β) (Ψ Γ : MatrixMap γ δ) :
    MatrixMap.kron Φ (Ψ + Γ) = MatrixMap.kron Φ Ψ + MatrixMap.kron Φ Γ := by
  apply LinearMap.ext
  intro X
  ext i j
  simp only [MatrixMap.kron, LinearMap.add_apply, Matrix.add_apply]
  show (∑ jc : γ, ∑ jc' : γ, ∑ ia : α, ∑ ia' : α,
      X (ia, jc) (ia', jc') * Φ (Matrix.single ia ia' 1) i.1 j.1 *
        (Ψ (Matrix.single jc jc' 1) i.2 j.2 +
          Γ (Matrix.single jc jc' 1) i.2 j.2)) =
    ((∑ jc : γ, ∑ jc' : γ, ∑ ia : α, ∑ ia' : α,
        X (ia, jc) (ia', jc') * Φ (Matrix.single ia ia' 1) i.1 j.1 *
          Ψ (Matrix.single jc jc' 1) i.2 j.2) +
    (∑ jc : γ, ∑ jc' : γ, ∑ ia : α, ∑ ia' : α,
        X (ia, jc) (ia', jc') * Φ (Matrix.single ia ia' 1) i.1 j.1 *
          Γ (Matrix.single jc jc' 1) i.2 j.2))
  simp only [mul_add, Finset.sum_add_distrib]

private theorem kron_sum_right_t4 {α β γ δ ι : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    [Fintype ι] (Φ : MatrixMap α β) (Ψ : ι → MatrixMap γ δ) :
    MatrixMap.kron Φ (∑ i, Ψ i) = ∑ i, MatrixMap.kron Φ (Ψ i) := by
  classical
  have hsum : ∀ s : Finset ι,
      MatrixMap.kron Φ (∑ i ∈ s, Ψ i) = ∑ i ∈ s, MatrixMap.kron Φ (Ψ i) := by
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
        rw [kron_add_right_t4, ih]
  simpa using hsum Finset.univ

private theorem idChannel_map_comp_self_t4 {r : Type} [Fintype r] [DecidableEq r] :
    (Channel.idChannel r).map.comp (Channel.idChannel r).map = (Channel.idChannel r).map := by
  rw [Channel.idChannel_map_eq_linearMap_id, LinearMap.id_comp]

private theorem inOf_apply_t4 {r a b e : Type} [Fintype r] [DecidableEq r] [Fintype a]
    [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (X : CMatrix (r × (a × b))) (S : CMatrix (e × e))
    (ρ ρ' : r) (α α' : a) (β β' : b) (σA σA' σB σB' : e) :
    inOf X S (ρ, ((α, σA), (β, σB))) (ρ', ((α', σA'), (β', σB'))) =
      X (ρ, (α, β)) (ρ', (α', β')) * S (σA, σB) (σA', σB') := by
  simp only [inOf, Matrix.submatrix_apply, inputEquiv, Equiv.coe_fn_symm_mk,
    Matrix.kronecker, Matrix.kroneckerMap_apply]

private theorem partialTraceB_single_t4 {a e : Type} [Fintype a] [DecidableEq a]
    [Fintype e] [DecidableEq e] (i i' : a × e) (α α' : a) :
    MatrixMap.partialTraceB a e (Matrix.single i i' (1 : ℂ)) α α' =
      if i.1 = α ∧ i'.1 = α' ∧ i.2 = i'.2 then 1 else 0 := by
  change (QIT.partialTraceB (a := a) (b := e) (Matrix.single i i' (1 : ℂ))) α α' = _
  simp only [QIT.partialTraceB, Matrix.single_apply]
  by_cases h : i.1 = α ∧ i'.1 = α' ∧ i.2 = i'.2
  · rcases h with ⟨h1, h2, h3⟩
    rw [ite_eq_left ⟨h1, h2, h3⟩]
    have hi : i = (α, i.2) := Prod.ext h1 rfl
    have hi' : i' = (α', i.2) := Prod.ext h2 h3.symm
    rw [Finset.sum_eq_single i.2]
    · rw [ite_eq_left ⟨hi, hi'⟩]
    · intro x _ hx
      rw [ite_eq_right]
      intro hc
      exact hx (congrArg Prod.snd hc.1).symm
    · intro hnot
      simp at hnot
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro x _
    rw [ite_eq_right]
    intro hc
    apply h
    refine ⟨?_, ?_, ?_⟩
    · rw [hc.1]
    · rw [hc.2]
    · have a1 := congrArg Prod.snd hc.1
      have a2 := congrArg Prod.snd hc.2
      rw [a1, a2]

private theorem ite_and_one_t4 (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P ∧ Q then (1 : ℂ) else 0) =
      (if P then (1 : ℂ) else 0) * (if Q then (1 : ℂ) else 0) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

private theorem sum_mul_ite_eq_right_t4 {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : ι → ℂ) (a : ι) :
    (∑ x, f x * (if x = a then (1 : ℂ) else 0)) = f a := by
  rw [Fintype.sum_eq_single a]
  · simp
  · intro x hx
    rw [ite_eq_right hx]
    simp

private theorem sum_mul_ite_eq_left_t4 {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : ι → ℂ) (a : ι) :
    (∑ x, f x * (if a = x then (1 : ℂ) else 0)) = f a := by
  rw [Fintype.sum_eq_single a]
  · simp
  · intro x hx
    have h : ¬ a = x := fun h' => hx h'.symm
    rw [ite_eq_right h]
    simp

private theorem sum_mul_const_t4 {ι : Type} [Fintype ι] (f : ι → ℂ) (c : ℂ) :
    (∑ x, f x * c) = (∑ x, f x) * c := by
  rw [Finset.sum_mul]

private theorem sum_const_mul_t4 {ι : Type} [Fintype ι] (c : ℂ) (f : ι → ℂ) :
    (∑ x, c * f x) = c * (∑ x, f x) := by
  rw [Finset.mul_sum]

private theorem sum_collapse_kron_t4 {a b e : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (F : ((a × e) × (b × e)) → ((a × e) × (b × e)) → ℂ) (α α' : a) (β β' : b) :
    (∑ x : b, ∑ x1 : e,
      (∑ x2 : a, ∑ x3 : e,
        F ((x2, x3), (x, x1)) ((α', x3), (β', x1)) *
          (if x2 = α then (1 : ℂ) else 0)) *
        (if x = β then (1 : ℂ) else 0)) =
      ∑ σA : e, ∑ σB : e, F ((α, σA), (β, σB)) ((α', σA), (β', σB)) := by
  simp only [sum_mul_ite_eq_right_t4, sum_mul_const_t4]
  rw [Finset.sum_comm]

private theorem kron_partialTraceB_apply_t4 {a b e : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (M : CMatrix ((a × e) × (b × e))) (α α' : a) (β β' : b) :
    MatrixMap.kron (MatrixMap.partialTraceB a e) (MatrixMap.partialTraceB b e)
        M (α, β) (α', β') =
      ∑ σA : e, ∑ σB : e, M ((α, σA), (β, σB)) ((α', σA), (β', σB)) := by
  change (∑ jc : b × e, ∑ jc' : b × e, ∑ ia : a × e, ∑ ia' : a × e,
      M (ia, jc) (ia', jc') *
        (MatrixMap.partialTraceB a e (Matrix.single ia ia' (1 : ℂ))) α α' *
        (MatrixMap.partialTraceB b e (Matrix.single jc jc' (1 : ℂ))) β β') = _
  simp only [partialTraceB_single_t4, Fintype.sum_prod_type]
  simp only [← mul_assoc, ite_and_one_t4]
  simp only [sum_mul_ite_eq_right_t4, sum_mul_ite_eq_left_t4, sum_mul_const_t4]
  exact sum_collapse_kron_t4 (fun p q => M p q) α α' β β'

private theorem trace_inOf_slice_t4 {r a b e : Type} [Fintype r] [DecidableEq r]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (X : CMatrix (r × (a × b))) (S : CMatrix (e × e)) (ρ ρ' : r) :
    Matrix.trace (fun j j' : (a × e) × (b × e) => inOf X S (ρ, j) (ρ', j')) =
      (MatrixMap.partialTraceB r (a × b) X) ρ ρ' * Matrix.trace S := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, inOf_apply_t4,
    MatrixMap.partialTraceB, LinearMap.coe_mk, AddHom.coe_mk, QIT.partialTraceB,
    Fintype.sum_prod_type]
  rw [Fintype.sum_mul_sum]
  simp only [Fintype.sum_mul_sum]

private theorem terminalLeaf_map_inOf_t4 {r a b : Type} [Fintype r] [DecidableEq r]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (m : ℕ)
    (X : CMatrix (r × (a × b))) (S : CMatrix (Slot m × Slot m)) :
    ((Channel.idChannel r).prod (terminalLeaf (a := a) (b := b) m).realization).map
        (inOf X S) = S.trace • X := by
  ext x y
  rcases x with ⟨ρ, xab⟩
  rcases xab with ⟨α, β⟩
  rcases y with ⟨ρ', yab⟩
  rcases yab with ⟨α', β'⟩
  change MatrixMap.kron (Channel.idChannel r).map
      (MatrixMap.kron (MatrixMap.partialTraceB a (Slot m))
        (MatrixMap.partialTraceB b (Slot m)))
      (inOf X S) (ρ, (α, β)) (ρ', (α', β')) =
    (S.trace • X) (ρ, (α, β)) (ρ', (α', β'))
  rw [MatrixMap.kron_idChannel_left_apply_slice
    (Φ := MatrixMap.kron (MatrixMap.partialTraceB a (Slot m))
      (MatrixMap.partialTraceB b (Slot m)))
    (X := inOf X S) (ad := (ρ, (α, β))) (ad' := (ρ', (α', β')))]
  rw [kron_partialTraceB_apply_t4
    (M := fun j j' : (a × Slot m) × (b × Slot m) => inOf X S (ρ, j) (ρ', j'))
    (α := α) (α' := α') (β := β) (β' := β')]
  simp only [inOf_apply_t4, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
    Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [mul_comm]

private theorem overflowLeaf_map_inOf_t4 {r a b : Type} [Fintype r] [DecidableEq r]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty a] [Nonempty b]
    (m : ℕ) (X : CMatrix (r × (a × b))) (S : CMatrix (Slot m × Slot m)) :
    ((Channel.idChannel r).prod (overflowLeaf (a := a) (b := b) m).realization).map
        (inOf X S) =
      S.trace • Matrix.kronecker (MatrixMap.partialTraceB r (a × b) X)
        (overflowState a b).matrix := by
  ext x y
  rcases x with ⟨ρ, xab⟩
  rcases xab with ⟨α, β⟩
  rcases y with ⟨ρ', yab⟩
  rcases yab with ⟨α', β'⟩
  change MatrixMap.kron (Channel.idChannel r).map
      (MatrixMap.kron (Channel.replacer (a := a × Slot m) (State.maximallyMixed a)).map
        (Channel.replacer (a := b × Slot m) (State.maximallyMixed b)).map)
      (inOf X S) (ρ, (α, β)) (ρ', (α', β')) =
    (S.trace • Matrix.kronecker (MatrixMap.partialTraceB r (a × b) X)
      (overflowState a b).matrix) (ρ, (α, β)) (ρ', (α', β'))
  rw [MatrixMap.kron_idChannel_left_apply_slice
    (Φ := MatrixMap.kron (Channel.replacer (a := a × Slot m) (State.maximallyMixed a)).map
      (Channel.replacer (a := b × Slot m) (State.maximallyMixed b)).map)
    (X := inOf X S) (ad := (ρ, (α, β))) (ad' := (ρ', (α', β')))]
  rw [replacer_prod_map (State.maximallyMixed a) (State.maximallyMixed b)
    (fun j j' : (a × Slot m) × (b × Slot m) => inOf X S (ρ, j) (ρ', j'))]
  rw [trace_inOf_slice_t4 X S ρ ρ']
  simp only [overflowState, Matrix.smul_apply, smul_eq_mul, Matrix.kronecker,
    Matrix.kroneckerMap_apply]
  ring

private theorem partialTraceB_kron_conj_t4 {r s : Type} [Fintype r] [DecidableEq r]
    [Fintype s] [DecidableEq s] (V : CMatrix s) (X : CMatrix (r × s))
    (hV : V ∈ Matrix.unitaryGroup s ℂ) :
    MatrixMap.partialTraceB r s
        (Matrix.kronecker (1 : CMatrix r) V * X *
          (Matrix.kronecker (1 : CMatrix r) V)ᴴ) =
      MatrixMap.partialTraceB r s X := by
  have hVH : Vᴴ ∈ Matrix.unitaryGroup s ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    have h := (Matrix.mem_unitaryGroup_iff').mp hV
    simpa [Matrix.star_eq_conjTranspose] using h
  let U : Matrix.unitaryGroup s ℂ := ⟨Vᴴ, hVH⟩
  have hk : (Matrix.kronecker (1 : CMatrix r) Vᴴ)ᴴ =
      Matrix.kronecker (1 : CMatrix r) V := by
    change (Matrix.kroneckerMap (fun x1 x2 : ℂ => x1 * x2) (1 : CMatrix r) Vᴴ)ᴴ =
      Matrix.kroneckerMap (fun x1 x2 : ℂ => x1 * x2) (1 : CMatrix r) V
    rw [Matrix.conjTranspose_kronecker]
    simp
  have hk' : (Matrix.kronecker (1 : CMatrix r) V)ᴴ =
      Matrix.kronecker (1 : CMatrix r) Vᴴ := by
    change (Matrix.kroneckerMap (fun x1 x2 : ℂ => x1 * x2) (1 : CMatrix r) V)ᴴ =
      Matrix.kroneckerMap (fun x1 x2 : ℂ => x1 * x2) (1 : CMatrix r) Vᴴ
    rw [Matrix.conjTranspose_kronecker]
    simp
  have h := QIT.partialTraceB_right_unitary_conj (a := r) (b := s) X U
  have h' : QIT.partialTraceB (a := r) (b := s)
      ((Matrix.kronecker (1 : CMatrix r) Vᴴ)ᴴ * X *
        Matrix.kronecker (1 : CMatrix r) Vᴴ) =
      QIT.partialTraceB (a := r) (b := s) X := by
    simpa [U, Matrix.star_eq_conjTranspose] using h
  rw [hk] at h'
  change QIT.partialTraceB (a := r) (b := s)
      (Matrix.kronecker (1 : CMatrix r) V * X *
        (Matrix.kronecker (1 : CMatrix r) V)ᴴ) =
    QIT.partialTraceB (a := r) (b := s) X
  rw [hk']
  exact h'

private theorem aliceBob_with_ref_map_t4 {r a b a' b' c d o1 o2 : Type}
    [Fintype r] [DecidableEq r] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b']
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype o1] [Fintype o2]
    (M : FiniteInstrument a a' o1) (N : FiniteInstrument b b' o2)
    (next : o1 → o2 → MultiRoundLOCC a' b' c d)
    (Z : CMatrix (r × (a × b))) :
    ((Channel.idChannel r).prod
      (MultiRoundLOCC.alice M (fun _ => 0)
        (fun r1 => MultiRoundLOCC.bob N (fun _ => 0)
          (fun r2 => next r1 r2))).realization).map Z =
      ∑ r1 : o1, ∑ r2 : o2,
        ((Channel.idChannel r).prod (next r1 r2).realization).map
          (MatrixMap.kron (Channel.idChannel r).map
            (MatrixMap.kron (M.branch r1) (N.branch r2)) Z) := by
  let T : MultiRoundLOCC a b c d :=
    MultiRoundLOCC.alice M (fun _ => 0)
      (fun r1 => MultiRoundLOCC.bob N (fun _ => 0) (fun r2 => next r1 r2))
  have hT : T.realization.map =
      ∑ r1 : o1, ∑ r2 : o2,
        (next r1 r2).realization.map.comp
          (MatrixMap.kron (M.branch r1) (N.branch r2)) := by
    apply LinearMap.ext
    intro Y
    rw [MultiRoundLOCC.aliceBob_realization_map M N (fun _ => 0) (fun _ => 0) next Y]
    simp only [LinearMap.sum_apply, LinearMap.comp_apply]
  change MatrixMap.kron (Channel.idChannel r).map T.realization.map Z = _
  rw [hT]
  simp only [kron_sum_right_t4, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro r1 _
  apply Finset.sum_congr rfl
  intro r2 _
  rw [show MatrixMap.kron (Channel.idChannel r).map
        ((next r1 r2).realization.map.comp
          (MatrixMap.kron (M.branch r1) (N.branch r2))) Z =
      MatrixMap.kron ((Channel.idChannel r).map.comp (Channel.idChannel r).map)
        ((next r1 r2).realization.map.comp
          (MatrixMap.kron (M.branch r1) (N.branch r2))) Z by
    rw [idChannel_map_comp_self_t4]]
  rw [← MatrixMap.kron_comp_apply_general (Channel.idChannel r).map
    (next r1 r2).realization.map (Channel.idChannel r).map
    (MatrixMap.kron (M.branch r1) (N.branch r2)) Z]
  rfl

/-! ## Ideal unitary identities -/

private theorem om_nil_of_gates_eq {a b : Type} {m : ℕ} (st : LoopState a b m)
    (hg : st.gates = []) : om st = 0 := by
  rcases st with ⟨gates, stage, cfg⟩
  cases hg
  exact om_nil stage cfg

private theorem idealUnitary_nil_of_gates_eq {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {m : ℕ} (st : LoopState a b m) (hg : st.gates = []) :
    st.idealUnitary = 1 := by
  rcases st with ⟨gates, stage, cfg⟩
  cases hg
  rfl

private theorem idealUnitary_advance {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {m : ℕ} (st : LoopState a b m) (gs : List (Gate a b)) :
    (st.advance gs).idealUnitary = gateProduct gs := by
  cases gs with
  | nil => rfl
  | cons g gs =>
      simp [LoopState.advance, LoopState.idealUnitary, gateProduct, correctionAngle]

private theorem idealUnitary_eq_tail_mul_rotation {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {m : ℕ} (st : LoopState a b m) {g : Gate a b}
    {gs : List (Gate a b)} (hg : st.gates = g :: gs) :
    st.idealUnitary = gateProduct gs * rotationGate st.theta g.2.1 g.2.2 := by
  have hθ : st.theta = correctionAngle st.stage g.1 := by simp [LoopState.theta, hg]
  unfold LoopState.idealUnitary
  rw [hg, hθ]

private theorem idealUnitary_double {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {m : ℕ} (st : LoopState a b m) {g : Gate a b}
    {gs : List (Gate a b)} (hg : st.gates = g :: gs) {q : Fin st.cfg.k} :
    ((st.consume q).double).idealUnitary =
      gateProduct gs * rotationGate (correctionAngle (st.stage + 1) g.1) g.2.1 g.2.2 := by
  unfold LoopState.idealUnitary
  simp only [LoopState.consume, LoopState.double]
  rw [hg]

private theorem correctionAngle_succ_neg {j : ℕ} {x : ℝ} :
    correctionAngle (j + 1) x + (-correctionAngle j x) = correctionAngle j x := by
  simp only [correctionAngle, pow_succ]
  ring

private theorem rotationGate_zero_t4 {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (A : CMatrix a) (B : CMatrix b) :
    rotationGate 0 A B = 1 := by
  simp [rotationGate]

private theorem kron_one_conjTranspose_t4 {r s : Type} [Fintype r] [DecidableEq r]
    [Fintype s] [DecidableEq s] (U : CMatrix s) :
    (Matrix.kronecker (1 : CMatrix r) U)ᴴ =
      Matrix.kronecker (1 : CMatrix r) Uᴴ := by
  change (Matrix.kroneckerMap (fun x1 x2 : ℂ => x1 * x2) (1 : CMatrix r) U)ᴴ =
    Matrix.kroneckerMap (fun x1 x2 : ℂ => x1 * x2) (1 : CMatrix r) Uᴴ
  rw [Matrix.conjTranspose_kronecker]
  simp

private theorem kron_one_mul_t4 {r s : Type} [Fintype r] [DecidableEq r]
    [Fintype s] [DecidableEq s] (U V : CMatrix s) :
    Matrix.kronecker (1 : CMatrix r) U * Matrix.kronecker (1 : CMatrix r) V =
      Matrix.kronecker (1 : CMatrix r) (U * V) := by
  change Matrix.kroneckerMap (fun x1 x2 : ℂ => x1 * x2) (1 : CMatrix r) U *
      Matrix.kroneckerMap (fun x1 x2 : ℂ => x1 * x2) (1 : CMatrix r) V =
    Matrix.kroneckerMap (fun x1 x2 : ℂ => x1 * x2) (1 : CMatrix r) (U * V)
  rw [← Matrix.mul_kronecker_mul]
  simp

private theorem kron_one_conj_comp_t4 {r s : Type} [Fintype r] [DecidableEq r]
    [Fintype s] [DecidableEq s] (W U : CMatrix s) (X : CMatrix (r × s)) :
    Matrix.kronecker (1 : CMatrix r) W *
      (Matrix.kronecker (1 : CMatrix r) U * X *
        (Matrix.kronecker (1 : CMatrix r) U)ᴴ) *
      (Matrix.kronecker (1 : CMatrix r) W)ᴴ =
    Matrix.kronecker (1 : CMatrix r) (W * U) * X *
      (Matrix.kronecker (1 : CMatrix r) (W * U))ᴴ := by
  rw [kron_one_conjTranspose_t4 W, kron_one_conjTranspose_t4 U,
    kron_one_conjTranspose_t4 (W * U)]
  rw [Matrix.conjTranspose_mul]
  rw [← kron_one_mul_t4 W U, ← kron_one_mul_t4 Uᴴ Wᴴ]
  noncomm_ring

private theorem prod_idChannel_seq'_map_t4 {r a b c d e f : Type}
    [Fintype r] [DecidableEq r] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
    [Fintype f] [DecidableEq f] (P : MultiRoundLOCC a b c d) (Q : MultiRoundLOCC c d e f)
    (Z : CMatrix (r × (a × b))) :
    ((Channel.idChannel r).prod (P.seq' Q).realization).map Z =
      ((Channel.idChannel r).prod Q.realization).map
        (((Channel.idChannel r).prod P.realization).map Z) := by
  change MatrixMap.kron (Channel.idChannel r).map (P.seq' Q).realization.map Z = _
  rw [MultiRoundLOCC.seq'_realization_map]
  rw [show MatrixMap.kron (Channel.idChannel r).map
        (Q.realization.map.comp P.realization.map) Z =
      MatrixMap.kron ((Channel.idChannel r).map.comp (Channel.idChannel r).map)
        (Q.realization.map.comp P.realization.map) Z by
    rw [idChannel_map_comp_self_t4]]
  rw [← MatrixMap.kron_comp_apply_general (Channel.idChannel r).map Q.realization.map
    (Channel.idChannel r).map P.realization.map Z]
  rfl

private theorem loc_withAngle_of_ne_t4 {m : ℕ} (c : SlotCfg m) (q : Fin c.k)
    (θ : ℝ) (j : Fin m) (hj : j ≠ c.pos q) :
    (c.withAngle q θ).loc j = c.loc j := by
  dsimp only [SlotCfg.withAngle]
  cases hf : (List.finRange c.k).find?
      (fun i : Fin c.k => decide (c.pos i = j)) with
  | none =>
      simp only [SlotCfg.loc, hf]
  | some i =>
      have hpi : c.pos i = j := by
        have := List.find?_some hf
        simpa using this
      have hiq : i ≠ q := fun h => hj (by rw [← hpi, h])
      simp only [SlotCfg.loc, hf, Function.update_of_ne hiq]

private theorem loc_consume_withAngle_t4 {m' : ℕ} (c : SlotCfg (m' + 1)) (q : Fin c.k)
    (θ : ℝ) (j : Fin (m' + 1)) :
    ((c.withAngle q θ).consume q).loc j = (c.consume q).loc j := by
  by_cases hj : j = c.pos q
  · subst hj
    have h1 : ((c.withAngle q θ).consume q).loc ((c.withAngle q θ).pos q) = deadAmp :=
      SlotCfg.loc_consume_pos (c.withAngle q θ) q
    have h2 : (c.consume q).loc (c.pos q) = deadAmp := SlotCfg.loc_consume_pos c q
    exact h1.trans h2.symm
  · have h1 : ((c.withAngle q θ).consume q).loc j = (c.withAngle q θ).loc j :=
      SlotCfg.loc_consume_of_ne (c.withAngle q θ) q j hj
    have h2 : (c.consume q).loc j = c.loc j := SlotCfg.loc_consume_of_ne c q j hj
    rw [h1, h2]
    exact loc_withAngle_of_ne_t4 c q θ j hj

private theorem amp_consume_withAngle_t4 {m' : ℕ} (c : SlotCfg (m' + 1)) (q : Fin c.k)
    (θ : ℝ) :
    ((c.withAngle q θ).consume q).amp = (c.consume q).amp := by
  funext ss
  unfold SlotCfg.amp
  apply Finset.prod_congr rfl
  intro j _
  rw [loc_consume_withAngle_t4 c q θ j]

private theorem pure_state_withAngle_consume_t4 {m' : ℕ} (c : SlotCfg (m' + 1)) (q : Fin c.k)
    (θ : ℝ) :
    ((c.withAngle q θ).consume q).pure.state.matrix = (c.consume q).pure.state.matrix := by
  ext ss tt
  simp only [PureVector.state_matrix, rankOneMatrix_apply, SlotCfg.pure]
  rw [amp_consume_withAngle_t4 c q θ]

private theorem addressedResetXInstrument_withAngle_t4 {a : Type} [Fintype a] [DecidableEq a]
    {m' : ℕ} (c : SlotCfg (m' + 1)) (q : Fin c.k) (θ : ℝ) (A : CMatrix a)
    (hA : A.IsHermitian) (hA2 : A * A = 1) :
    addressedResetXInstrument (c.withAngle q θ) q A hA hA2 =
      addressedResetXInstrument c q A hA hA2 := by
  dsimp only [SlotCfg.withAngle]
  rfl

private theorem pure_state_angleCfg_consume_t4 {m' : ℕ} (c : SlotCfg (m' + 1)) (q : Fin c.k)
    (θ : ℝ) :
    ((angleCfg c q θ).consume q).pure.state.matrix = (c.consume q).pure.state.matrix :=
  pure_state_withAngle_consume_t4 c q θ

private theorem addressedResetXInstrument_angleCfg_t4 {a : Type} [Fintype a] [DecidableEq a]
    {m' : ℕ} (c : SlotCfg (m' + 1)) (q : Fin c.k) (θ : ℝ) (A : CMatrix a)
    (hA : A.IsHermitian) (hA2 : A * A = 1) :
    addressedResetXInstrument (angleCfg c q θ) q A hA hA2 =
      addressedResetXInstrument c q A hA hA2 :=
  addressedResetXInstrument_withAngle_t4 c q θ A hA hA2

private theorem addressedStage_branch_pair_t4 {r a b : Type} [Fintype r] [DecidableEq r]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {m' : ℕ}
    (c : SlotCfg (m' + 1)) (q : Fin c.k) (θ : ℝ) (hang : c.ang q = θ)
    (A : CMatrix a) (B : CMatrix b) (hA : A.IsHermitian) (hA2 : A * A = 1)
    (hB : B.IsHermitian) (hB2 : B * B = 1) (m1 m2 : Fin 2)
    (X : CMatrix (r × (a × b))) :
    MatrixMap.kron (Channel.idChannel r).map
        (MatrixMap.kron ((addressedResetXInstrument c q A hA hA2).branch m1)
          ((addressedResetXInstrument c q B hB hB2).branch m2))
        (inOf X (c.pure.state.matrix)) =
      (1 / 4 : ℂ) • inOf
        ((Matrix.kronecker (1 : CMatrix r) (rotationGate (outcomeSign m1 m2 * θ) A B)) * X *
          (Matrix.kronecker (1 : CMatrix r)
            (rotationGate (outcomeSign m1 m2 * θ) A B))ᴴ)
        ((c.consume q).pure.state.matrix) := by
  exact addressedStage_branch c q θ hang A B hA hA2 hB hB2 (m1, m2) X

private theorem idealUnitary_stage_zero {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {m : ℕ} (gs : List (Gate a b)) (cfg : SlotCfg m) :
    (⟨gs, 0, cfg⟩ : LoopState a b m).idealUnitary = gateProduct gs := by
  cases gs with
  | nil => rfl
  | cons g gs => simp [LoopState.idealUnitary, gateProduct, correctionAngle]

private theorem idealUnitary_cons_stage {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {m : ℕ} (g : Gate a b) (gs : List (Gate a b))
    (stage : ℕ) (cfg : SlotCfg m) :
    (⟨g :: gs, stage, cfg⟩ : LoopState a b m).idealUnitary =
      gateProduct gs * rotationGate (correctionAngle stage g.1) g.2.1 g.2.2 := rfl

private theorem gateProduct_mul_rotation_theta {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {m : ℕ} (st : LoopState a b m) {g : Gate a b}
    {gs : List (Gate a b)} (hg : st.gates = g :: gs) :
    gateProduct gs * rotationGate st.theta g.2.1 g.2.2 = st.idealUnitary :=
  (idealUnitary_eq_tail_mul_rotation st hg).symm

private theorem gateProduct_rotation_succ_mul_neg {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {m : ℕ} (st : LoopState a b m) {g : Gate a b}
    {gs : List (Gate a b)} (hg : st.gates = g :: gs)
    (hA2 : g.2.1 * g.2.1 = 1) (hB2 : g.2.2 * g.2.2 = 1) :
    (gateProduct gs * rotationGate (correctionAngle (st.stage + 1) g.1) g.2.1 g.2.2) *
      rotationGate (-st.theta) g.2.1 g.2.2 = st.idealUnitary := by
  have hθ : st.theta = correctionAngle st.stage g.1 := by simp [LoopState.theta, hg]
  rw [Matrix.mul_assoc, rotationGate_mul_rotationGate _ _ g.2.1 g.2.2 hA2 hB2]
  have harg : correctionAngle (st.stage + 1) g.1 + (-st.theta) = st.theta := by
    rw [hθ]
    exact correctionAngle_succ_neg
  rw [harg]
  exact (idealUnitary_eq_tail_mul_rotation st hg).symm

private theorem om_double_lit {a b : Type} {m : ℕ} (st : LoopState a b m) {g : Gate a b}
    {gs : List (Gate a b)} (hg : st.gates = g :: gs) (q : Fin st.cfg.k) :
    om (st.consume q).double =
      om (⟨g :: gs, st.stage + 1, st.cfg.consume q⟩ : LoopState a b m) := by
  unfold LoopState.consume LoopState.double
  rw [hg]

private theorem om_advance_lit {a b : Type} {m : ℕ} (st : LoopState a b m)
    (gs : List (Gate a b)) (q : Fin st.cfg.k) :
    om ((st.consume q).advance gs) =
      om (⟨gs, 0, st.cfg.consume q⟩ : LoopState a b m) := rfl

private theorem kron_one_conj_comp_km_t4 {r s : Type} [Fintype r] [DecidableEq r]
    [Fintype s] [DecidableEq s] (W U : CMatrix s) (X : CMatrix (r × s)) :
    Matrix.kroneckerMap (fun x1 x2 : ℂ => x1 * x2) (1 : CMatrix r) W *
      (Matrix.kroneckerMap (fun x1 x2 : ℂ => x1 * x2) (1 : CMatrix r) U * X *
        (Matrix.kroneckerMap (fun x1 x2 : ℂ => x1 * x2) (1 : CMatrix r) U)ᴴ) *
      (Matrix.kroneckerMap (fun x1 x2 : ℂ => x1 * x2) (1 : CMatrix r) W)ᴴ =
    Matrix.kroneckerMap (fun x1 x2 : ℂ => x1 * x2) (1 : CMatrix r) (W * U) * X *
      (Matrix.kroneckerMap (fun x1 x2 : ℂ => x1 * x2) (1 : CMatrix r) (W * U))ᴴ := by
  simpa only [Matrix.kronecker] using kron_one_conj_comp_t4 W U X

private theorem partialTraceB_kron_conj_km_t4 {r s : Type} [Fintype r] [DecidableEq r]
    [Fintype s] [DecidableEq s] (V : CMatrix s) (X : CMatrix (r × s))
    (hV : V ∈ Matrix.unitaryGroup s ℂ) :
    MatrixMap.partialTraceB r s
        (Matrix.kroneckerMap (fun x1 x2 : ℂ => x1 * x2) (1 : CMatrix r) V * X *
          (Matrix.kroneckerMap (fun x1 x2 : ℂ => x1 * x2) (1 : CMatrix r) V)ᴴ) =
      MatrixMap.partialTraceB r s X := by
  simpa only [Matrix.kronecker] using partialTraceB_kron_conj_t4 V X hV

/-! ## The closed form -/

/-- `loopTree_closedForm`: exact action of the adaptive tree on `X ⊗ slotPure cfg`
for every matrix `X` with a finite reference register. -/
theorem loopTree_closedForm {a b r : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Nonempty a] [Nonempty b] [Fintype r] [DecidableEq r] {m : ℕ}
    (st : LoopState a b m)
    (hinv : ∀ g ∈ st.gates, (g.2.1).IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
      (g.2.2).IsHermitian ∧ g.2.2 * g.2.2 = 1) (X : CMatrix (r × (a × b))) :
    ((Channel.idChannel r).prod (loopTree st hinv).realization).map
        (inOf X st.cfg.pure.state.matrix) =
      ((1 - om st : ℝ) : ℂ) •
          (Matrix.kronecker (1 : CMatrix r) st.idealUnitary * X *
            (Matrix.kronecker (1 : CMatrix r) st.idealUnitary)ᴴ) +
        ((om st : ℝ) : ℂ) •
          Matrix.kronecker (MatrixMap.partialTraceB r (a × b) X) (overflowState a b).matrix := by
  refine loopTree.induct (a := a) (b := b)
    (motive := fun (m : ℕ) (st : LoopState a b m)
      (hinv : ∀ g ∈ st.gates, (g.2.1).IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
        (g.2.2).IsHermitian ∧ g.2.2 * g.2.2 = 1) =>
      ∀ X : CMatrix (r × (a × b)),
        ((Channel.idChannel r).prod (loopTree st hinv).realization).map
            (inOf X st.cfg.pure.state.matrix) =
          ((1 - om st : ℝ) : ℂ) •
              (Matrix.kronecker (1 : CMatrix r) st.idealUnitary * X *
                (Matrix.kronecker (1 : CMatrix r) st.idealUnitary)ᴴ) +
            ((om st : ℝ) : ℂ) •
              Matrix.kronecker (MatrixMap.partialTraceB r (a × b) X)
                (overflowState a b).matrix)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ m st hinv X
  · intro m st hinv hg X
    rw [loopTree_eq_nil st hinv hg]
    rw [terminalLeaf_map_inOf_t4]
    have htrace : Matrix.trace st.cfg.pure.state.matrix = 1 :=
      st.cfg.pure.state.trace_eq_one
    rw [htrace, one_smul]
    have hom : om st = 0 := om_nil_of_gates_eq st hg
    have hU : st.idealUnitary = 1 := idealUnitary_nil_of_gates_eq st hg
    rw [hom, hU]
    simp
  · intro m st hinv g gs hg h0 ih X
    rw [loopTree_eq_zero_angle st hinv hg h0]
    have hih := ih X
    rw [hih]
    have htheta : st.theta = 0 := h0
    have hom : om st = om (st.advance gs) := om_zero_angle st h0 hg
    have hU : st.idealUnitary = (st.advance gs).idealUnitary := by
      rw [idealUnitary_eq_tail_mul_rotation st hg, idealUnitary_advance]
      rw [htheta, rotationGate_zero_t4]
      simp
    rw [hom, hU]
    simp only [LoopState.advance]
  · intro g gs st hmem hinv hg hne hle X
    rw [loopTree_eq_weak_zero st hinv hg hne hle]
    rw [overflowLeaf_map_inOf_t4]
    have htrace : Matrix.trace st.cfg.pure.state.matrix = 1 :=
      st.cfg.pure.state.trace_eq_one
    rw [htrace, one_smul]
    have hk : st.cfg.k = 0 := by
      have := st.cfg.hfit
      omega
    have hq : st.cfg.findGroup (groupOf st.theta) = none := by
      cases hfg : st.cfg.findGroup (groupOf st.theta) with
      | none => rfl
      | some q =>
        exfalso
        have := q.isLt
        omega
    have hom : om st = 1 := om_overflow_weak st hne hle hg hq
    rw [hom]
    simp
  · intro g gs m' st hmem hinv hg hne hle hq X
    rw [loopTree_eq_weak_none st hinv hg hne hle hq]
    rw [overflowLeaf_map_inOf_t4]
    have htrace : Matrix.trace st.cfg.pure.state.matrix = 1 :=
      st.cfg.pure.state.trace_eq_one
    rw [htrace, one_smul]
    have hom : om st = 1 := om_overflow_weak st hne hle hg hq
    rw [hom]
    simp
  · intro g gs m' st hmem hinv hg hne hle q hq ih1 ih2 X
    simp only [wfParam] at hq ih1 ih2
    change Fin st.cfg.k at q
    rw [loopTree_eq_weak_some st hinv hg hne hle hq]
    unfold weakStageTree
    rw [prod_idChannel_seq'_map_t4]
    have hhh : 1 ≤ groupOf st.theta := by
      apply groupOf_pos
      · exact abs_pos.mpr hne
      · exact hle
    have hθθ : |st.theta| ≤ (1 / 2 : ℝ) ^ groupOf st.theta :=
      (groupOf_spec (abs_pos.mpr hne) (hle.trans (by norm_num))).2
    have hang : st.cfg.ang q = (1 / 2 : ℝ) ^ groupOf st.theta :=
      SlotCfg.findGroup_some hq
    rw [conversionNode_map st.cfg q hhh st.theta hθθ hang X]
    rw [← angleCfg_eq_withAngle st.cfg q st.theta]
    have hang' : (angleCfg st.cfg q st.theta).ang q = st.theta := by
      dsimp only [angleCfg]
      exact Function.update_self q st.theta st.cfg.ang
    have hA := hinv g (by rw [hg]; exact List.mem_cons_self)
    rw [aliceBob_with_ref_map_t4]
    have hMA : addressedResetXInstrument (angleCfg st.cfg q st.theta) q g.2.1 hA.1 hA.2.1 =
        addressedResetXInstrument st.cfg q g.2.1 hA.1 hA.2.1 :=
      addressedResetXInstrument_angleCfg_t4 st.cfg q st.theta g.2.1 hA.1 hA.2.1
    have hMB : addressedResetXInstrument (angleCfg st.cfg q st.theta) q g.2.2 hA.2.2.1 hA.2.2.2 =
        addressedResetXInstrument st.cfg q g.2.2 hA.2.2.1 hA.2.2.2 :=
      addressedResetXInstrument_angleCfg_t4 st.cfg q st.theta g.2.2 hA.2.2.1 hA.2.2.2
    simp only [← hMA, ← hMB]
    simp_rw [addressedStage_branch_pair_t4 (angleCfg st.cfg q st.theta) q st.theta hang'
      g.2.1 g.2.2 hA.1 hA.2.1 hA.2.2.1 hA.2.2.2]
    simp_rw [pure_state_angleCfg_consume_t4 st.cfg q st.theta]
    simp only [map_smul]
    simp only [Fin.sum_univ_two]
    norm_num [outcomeParity]
    let Xp : CMatrix (r × (a × b)) :=
      Matrix.kronecker (1 : CMatrix r) (rotationGate st.theta g.2.1 g.2.2) * X *
        (Matrix.kronecker (1 : CMatrix r) (rotationGate st.theta g.2.1 g.2.2))ᴴ
    let Xm : CMatrix (r × (a × b)) :=
      Matrix.kronecker (1 : CMatrix r) (rotationGate (-st.theta) g.2.1 g.2.2) * X *
        (Matrix.kronecker (1 : CMatrix r) (rotationGate (-st.theta) g.2.1 g.2.2))ᴴ
    have h1 := ih1 Xp
    have h2 := ih2 Xm
    dsimp only [Xp, Xm] at h1 h2
    simp only [Matrix.kronecker, PureVector.state_matrix] at h1 h2 ⊢
    rw [h1, h2]
    have hWs : (⟨gs, 0, st.cfg.consume q⟩ : LoopState a b (m' + 1)).idealUnitary =
        gateProduct gs :=
      idealUnitary_stage_zero gs _
    have hWf : (⟨g :: gs, st.stage + 1, st.cfg.consume q⟩ :
          LoopState a b (m' + 1)).idealUnitary =
        gateProduct gs * rotationGate (correctionAngle (st.stage + 1) g.1) g.2.1 g.2.2 :=
      idealUnitary_cons_stage g gs (st.stage + 1) (st.cfg.consume q)
    have hRp_mem : rotationGate st.theta g.2.1 g.2.2 ∈ Matrix.unitaryGroup (a × b) ℂ :=
      rotationGate_mem_unitaryGroup st.theta g.2.1 g.2.2 hA.1 hA.2.1 hA.2.2.1 hA.2.2.2
    have hRm_mem : rotationGate (-st.theta) g.2.1 g.2.2 ∈ Matrix.unitaryGroup (a × b) ℂ :=
      rotationGate_mem_unitaryGroup (-st.theta) g.2.1 g.2.2 hA.1 hA.2.1 hA.2.2.1 hA.2.2.2
    have hmap_p : MatrixMap.partialTraceB r (a × b)
        (Matrix.kroneckerMap (fun x1 x2 : ℂ => x1 * x2) 1
            (rotationGate st.theta g.2.1 g.2.2) * X *
          (Matrix.kroneckerMap (fun x1 x2 : ℂ => x1 * x2) 1
            (rotationGate st.theta g.2.1 g.2.2))ᴴ) =
        MatrixMap.partialTraceB r (a × b) X :=
      partialTraceB_kron_conj_km_t4 _ X hRp_mem
    have hmap_m : MatrixMap.partialTraceB r (a × b)
        (Matrix.kroneckerMap (fun x1 x2 : ℂ => x1 * x2) 1
            (rotationGate (-st.theta) g.2.1 g.2.2) * X *
          (Matrix.kroneckerMap (fun x1 x2 : ℂ => x1 * x2) 1
            (rotationGate (-st.theta) g.2.1 g.2.2))ᴴ) =
        MatrixMap.partialTraceB r (a × b) X :=
      partialTraceB_kron_conj_km_t4 _ X hRm_mem
    have hcomp_p : Matrix.kroneckerMap (fun x1 x2 : ℂ => x1 * x2) 1
          (gateProduct gs) *
        (Matrix.kroneckerMap (fun x1 x2 : ℂ => x1 * x2) 1
            (rotationGate st.theta g.2.1 g.2.2) * X *
          (Matrix.kroneckerMap (fun x1 x2 : ℂ => x1 * x2) 1
            (rotationGate st.theta g.2.1 g.2.2))ᴴ) *
        (Matrix.kroneckerMap (fun x1 x2 : ℂ => x1 * x2) 1 (gateProduct gs))ᴴ =
      Matrix.kroneckerMap (fun x1 x2 : ℂ => x1 * x2) 1 st.idealUnitary * X *
        (Matrix.kroneckerMap (fun x1 x2 : ℂ => x1 * x2) 1 st.idealUnitary)ᴴ := by
      rw [kron_one_conj_comp_km_t4 (gateProduct gs)
        (rotationGate st.theta g.2.1 g.2.2) X, gateProduct_mul_rotation_theta st hg]
    have hcomp_m :
        Matrix.kroneckerMap (fun x1 x2 : ℂ => x1 * x2) 1
            (gateProduct gs * rotationGate (correctionAngle (st.stage + 1) g.1)
              g.2.1 g.2.2) *
          (Matrix.kroneckerMap (fun x1 x2 : ℂ => x1 * x2) 1
              (rotationGate (-st.theta) g.2.1 g.2.2) * X *
            (Matrix.kroneckerMap (fun x1 x2 : ℂ => x1 * x2) 1
              (rotationGate (-st.theta) g.2.1 g.2.2))ᴴ) *
          (Matrix.kroneckerMap (fun x1 x2 : ℂ => x1 * x2) 1
              (gateProduct gs * rotationGate (correctionAngle (st.stage + 1) g.1)
                g.2.1 g.2.2))ᴴ =
        Matrix.kroneckerMap (fun x1 x2 : ℂ => x1 * x2) 1 st.idealUnitary * X *
          (Matrix.kroneckerMap (fun x1 x2 : ℂ => x1 * x2) 1 st.idealUnitary)ᴴ := by
      rw [kron_one_conj_comp_km_t4 _
        (rotationGate (-st.theta) g.2.1 g.2.2) X,
        gateProduct_rotation_succ_mul_neg st hg hA.2.1 hA.2.2.2]
    simp only [hWs, hWf]
    simp only [hcomp_p, hcomp_m, hmap_p, hmap_m]
    have homst : om st =
        (om (⟨gs, 0, st.cfg.consume q⟩ : LoopState a b (m' + 1)) +
          om (⟨g :: gs, st.stage + 1, st.cfg.consume q⟩ :
            LoopState a b (m' + 1))) / 2 := by
      rw [om_stage st hne hle hg hq]
      rw [om_advance_lit st gs q, om_double_lit st hg q]
    rw [homst]
    push_cast
    simp only [MatrixMap.partialTraceB, LinearMap.coe_mk, AddHom.coe_mk]
    module
  · intro g gs st hmem hinv hg hne hnotle X
    rw [loopTree_eq_high_zero st hinv hg hne hnotle]
    rw [overflowLeaf_map_inOf_t4]
    have htrace : Matrix.trace st.cfg.pure.state.matrix = 1 :=
      st.cfg.pure.state.trace_eq_one
    rw [htrace, one_smul]
    have htel : st.cfg.tele = 0 := by
      have := st.cfg.hfit
      omega
    have hom : om st = 1 :=
      om_overflow_tele st (not_le.1 hnotle) hg htel
    rw [hom]
    simp
  · intro g gs st hmem hinv hg hne hnotle X
    rw [loopTree_eq_high_one st hinv hg hne hnotle]
    rw [overflowLeaf_map_inOf_t4]
    have htrace : Matrix.trace st.cfg.pure.state.matrix = 1 :=
      st.cfg.pure.state.trace_eq_one
    rw [htrace, one_smul]
    have htel : st.cfg.tele = 0 := by
      have := st.cfg.hfit
      omega
    have hom : om st = 1 :=
      om_overflow_tele st (not_le.1 hnotle) hg htel
    rw [hom]
    simp
  · intro g gs m' st hmem hinv hg hne hnotle h ih X
    simp only [wfParam] at h ih
    rw [loopTree_eq_high_angle st hinv hg hne hnotle h]
    rw [prod_idChannel_seq'_map_t4]
    have hA := hinv g (by rw [hg]; exact List.mem_cons_self)
    rw [highAngleNode_map st.cfg h st.theta g.2.1 g.2.2 hA.1 hA.2.1 hA.2.2.1 hA.2.2.2 X]
    let R : CMatrix (a × b) := rotationGate st.theta g.2.1 g.2.2
    let X' : CMatrix (r × (a × b)) :=
      Matrix.kronecker (1 : CMatrix r) R * X * (Matrix.kronecker (1 : CMatrix r) R)ᴴ
    have hih := ih X'
    rw [hih]
    have hpt : MatrixMap.partialTraceB r (a × b) X' =
        MatrixMap.partialTraceB r (a × b) X := by
      dsimp only [X', R]
      exact partialTraceB_kron_conj_t4 (rotationGate st.theta g.2.1 g.2.2) X
        (rotationGate_mem_unitaryGroup st.theta g.2.1 g.2.2 hA.1 hA.2.1 hA.2.2.1 hA.2.2.2)
    have hom : om ((st.teleport h).advance gs) = om st :=
      (om_highAngle st (not_le.1 hnotle) hg h).symm
    have hchU : ((st.teleport h).advance gs).idealUnitary = gateProduct gs :=
      idealUnitary_advance (st.teleport h) gs
    have hstU : st.idealUnitary = gateProduct gs * R := by
      dsimp only [R]
      exact idealUnitary_eq_tail_mul_rotation st hg
    have hU : ((st.teleport h).advance gs).idealUnitary * R = st.idealUnitary := by
      rw [hchU, hstU]
    have hconj : Matrix.kronecker (1 : CMatrix r) ((st.teleport h).advance gs).idealUnitary *
        X' *
        (Matrix.kronecker (1 : CMatrix r) ((st.teleport h).advance gs).idealUnitary)ᴴ =
        Matrix.kronecker (1 : CMatrix r) st.idealUnitary * X *
          (Matrix.kronecker (1 : CMatrix r) st.idealUnitary)ᴴ := by
      dsimp only [X']
      rw [kron_one_conj_comp_t4 _ R X, hU]
    simp only [LoopState.advance, LoopState.teleport] at hom hchU hU hconj
    rw [hom, hpt, hconj]
  · intro g gs m' st hmem hinv hg hne hnotle hnf X
    rw [loopTree_eq_high_no_tele st hinv hg hne hnotle hnf]
    rw [overflowLeaf_map_inOf_t4]
    have htrace : Matrix.trace st.cfg.pure.state.matrix = 1 :=
      st.cfg.pure.state.trace_eq_one
    rw [htrace, one_smul]
    have htel : st.cfg.tele = 0 := by
      cases htel : st.cfg.tele with
      | zero => rfl
      | succ t =>
        exfalso
        apply hnf
        rw [htel]
        rfl
    have hom : om st = 1 :=
      om_overflow_tele st (not_le.1 hnotle) hg htel
    rw [hom]
    simp

private theorem idealUnitary_mem_unitaryGroup {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {m : ℕ} (st : LoopState a b m)
    (hinv : ∀ g ∈ st.gates, (g.2.1).IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
      (g.2.2).IsHermitian ∧ g.2.2 * g.2.2 = 1) :
    st.idealUnitary ∈ Matrix.unitaryGroup (a × b) ℂ := by
  cases hg : st.gates with
  | nil =>
      rw [idealUnitary_nil_of_gates_eq st hg]
      rw [Matrix.mem_unitaryGroup_iff]
      simp
  | cons g gs =>
      rw [idealUnitary_eq_tail_mul_rotation st hg]
      have htail : gateProduct gs ∈ Matrix.unitaryGroup (a × b) ℂ :=
        gateProduct_mem_unitaryGroup gs (fun g' hg' =>
          hinv g' (by rw [hg]; exact List.mem_cons_of_mem g hg'))
      have hA := hinv g (by rw [hg]; exact List.mem_cons_self)
      have hR : rotationGate st.theta g.2.1 g.2.2 ∈ Matrix.unitaryGroup (a × b) ℂ :=
        rotationGate_mem_unitaryGroup st.theta g.2.1 g.2.2 hA.1 hA.2.1 hA.2.2.1 hA.2.2.2
      exact Submonoid.mul_mem _ htail hR

/-- Specialization of the closed form to states: the tree on the ideal stock is
within `2 · om` of the ideal unitary conjugation. -/
theorem loopTree_error_le {a b r : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Nonempty a] [Nonempty b] [Fintype r] [DecidableEq r] {m : ℕ}
    (st : LoopState a b m)
    (hinv : ∀ g ∈ st.gates, (g.2.1).IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
      (g.2.2).IsHermitian ∧ g.2.2 * g.2.2 = 1) (τ : State (r × (a × b))) :
    traceNorm
      (((((Channel.idChannel r).prod (loopTree st hinv).realization).applyState
          ((τ.prod st.cfg.pure.state).reindex (inputEquiv r a b (Slot m)))).matrix) -
        ((Matrix.kronecker (1 : CMatrix r) st.idealUnitary) * τ.matrix *
          (Matrix.kronecker (1 : CMatrix r) st.idealUnitary)ᴴ)) ≤ 2 * om st := by
  let P : CMatrix (r × (a × b)) :=
    Matrix.kronecker (1 : CMatrix r) st.idealUnitary * τ.matrix *
      (Matrix.kronecker (1 : CMatrix r) st.idealUnitary)ᴴ
  let O : CMatrix (r × (a × b)) :=
    Matrix.kronecker (MatrixMap.partialTraceB r (a × b) τ.matrix)
      (overflowState a b).matrix
  change traceNorm (((Channel.idChannel r).prod
      (loopTree st hinv).realization).map (inOf τ.matrix st.cfg.pure.state.matrix) -
    P) ≤ 2 * om st
  rw [loopTree_closedForm st hinv τ.matrix]
  change traceNorm ((((1 - om st : ℝ) : ℂ) • P + ((om st : ℝ) : ℂ) • O) - P) ≤
    2 * om st
  have hdecomp : ((1 - om st : ℝ) : ℂ) • P + ((om st : ℝ) : ℂ) • O - P =
      ((om st : ℝ) : ℂ) • (O - P) := by
    have hcoeff : ((1 - om st : ℝ) : ℂ) = 1 - ((om st : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcoeff, sub_smul, one_smul, smul_sub]
    abel
  rw [hdecomp, traceNorm_real_smul_eq (om_nonneg st)]
  have hI : (1 : CMatrix r) ∈ Matrix.unitaryGroup r ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simp
  have hUid : st.idealUnitary ∈ Matrix.unitaryGroup (a × b) ℂ :=
    idealUnitary_mem_unitaryGroup st hinv
  have hU : Matrix.kronecker (1 : CMatrix r) st.idealUnitary ∈
      Matrix.unitaryGroup (r × (a × b)) ℂ := by
    simpa [Matrix.kronecker] using Matrix.kronecker_mem_unitary hI hUid
  let ρP : State (r × (a × b)) :=
    (unitaryChannel (Matrix.kronecker (1 : CMatrix r) st.idealUnitary) hU).applyState τ
  let ρO : State (r × (a × b)) := τ.marginalA.prod (overflowState a b)
  have hPmat : ρP.matrix = P := by
    change (unitaryChannel (Matrix.kronecker (1 : CMatrix r) st.idealUnitary) hU).map
      τ.matrix = P
    rw [unitaryChannel_map]
  have hOmat : ρO.matrix = O := by
    dsimp only [ρO, O, State.prod, State.marginalA_matrix, MatrixMap.partialTraceB,
      LinearMap.coe_mk, AddHom.coe_mk]
  have hdist : traceNorm (O - P) ≤ 2 := by
    have h := State.traceNormDistance_le_two ρO ρP
    simpa only [State.traceNormDistance, QIT.traceNormDistance, hOmat, hPmat] using h
  calc om st * traceNorm (O - P) ≤ om st * 2 :=
        mul_le_mul_of_nonneg_left hdist (om_nonneg st)
    _ = 2 * om st := by ring

end

end Decoupling.LOCC
