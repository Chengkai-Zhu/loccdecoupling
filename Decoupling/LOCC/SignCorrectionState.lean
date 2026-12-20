import Decoupling.LOCC.SignCorrectionSlot

/-!
# Loop state, overflow weight and moments for the sign-correction loop

This module provides the state space and the scalar recursions of the adaptive
sign-correction loop (issues #39–#41):

* `LoopState a b m`, a state indexed by the register size `m`, consisting of the
  remaining gate list, the current doubling stage and the slot configuration;
  the transitions `advance`, `double`, `consume` and `teleport` are total, and
  `idealUnitary` is the unitary applied by the completed branches.
* The two-component termination measure `LoopState.measure` driving the
  well-founded recursions. Its first component is the length of the gate list,
  so the high-angle branch — whose child advances to the tail of the gate list —
  decreases the measure through the first component; at a doubling step the
  second component strictly decreases by `groupOf_le_of_abs_le_half`.
* The overflow weight `om` of the capped tree, together with its six defining
  equations (empty list, zero angle, stage node, weak-angle overflow leaf,
  high-angle overflow leaf and high-angle node).
* The uncapped exponential moments `mgf h` (requests to group `h`) and `mgfTel`
  (high-angle requests), each with its six defining equations, including both
  overflow leaves, and the bounds `one_le_mgf`, `one_le_mgfTel`.
* The root configuration `rootCfg`, its size `rootSize` and state `rootState`,
  with the alive-pair count `rootCfg_alive`, the reserve count `rootCfg_tele` and
  the unitary identification `rootState_idealUnitary`.

The adaptive tree itself, its closed form and the potential/error estimates are
not declared in this module.
-/

open scoped BigOperators ComplexOrder MatrixOrder Matrix

open QIT

namespace Decoupling.LOCC

noncomputable section

/-! ## The loop state and its transitions -/

/-- **Indexed by the register size**: a loop state consists of the remaining gate
list, the current doubling stage and the slot configuration of the full register. -/
structure LoopState (a b : Type) (m : ℕ) where
  gates : List (Gate a b)
  stage : ℕ
  cfg : SlotCfg m

/-- The signed angle requested by the head gate at the current stage
(`0` on the empty list). -/
def LoopState.theta {a b : Type} {m : ℕ} (st : LoopState a b m) : ℝ :=
  match st.gates with
  | [] => 0
  | g :: _ => correctionAngle st.stage g.1

/-- Move to a new gate list at stage `0`, keeping the slot configuration. -/
def LoopState.advance {a b : Type} {m : ℕ} (st : LoopState a b m) (gs : List (Gate a b)) :
    LoopState a b m := ⟨gs, 0, st.cfg⟩

/-- Increase the doubling stage by one. -/
def LoopState.double {a b : Type} {m : ℕ} (st : LoopState a b m) : LoopState a b m :=
  ⟨st.gates, st.stage + 1, st.cfg⟩

/-- Consume the alive pair `q`, keeping the gate list and the stage. -/
def LoopState.consume {a b : Type} {m : ℕ} (st : LoopState a b m) (q : Fin st.cfg.k) :
    LoopState a b m := ⟨st.gates, st.stage, st.cfg.consume q⟩

/-- **D1**: teleportation changes the size index only; the high-angle child of
every recursion is `(st.teleport ht).advance gs`, so the head gate is completed
exactly once. -/
def LoopState.teleport {a b : Type} {m' t : ℕ} (st : LoopState a b (m' + 2))
    (ht : st.cfg.tele = t + 1) : LoopState a b m' := ⟨st.gates, st.stage, st.cfg.teleport ht⟩

/-- The ideal unitary of the remaining gate list at the current stage: the tail
product composed with the corrected rotation for the head gate (`1` on the empty
list). At stage `0` this is the product of the remaining gates. -/
def LoopState.idealUnitary {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {m : ℕ} (st : LoopState a b m) : CMatrix (a × b) :=
  match st.gates with
  | [] => 1
  | g :: gs => gateProduct gs * rotationGate (correctionAngle st.stage g.1) g.2.1 g.2.2

/-- **C1, D1**: the termination measure has two lexicographic components; the
high-angle node decreases the first (the gate list advances to its tail), and the
doubling node decreases the second (the stage increases while the head group is
fixed). -/
def LoopState.measure {a b : Type} {m : ℕ} (st : LoopState a b m) : ℕ × ℕ :=
  (st.gates.length,
    (st.gates.head?.map (fun g => groupOf g.1 + 1)).getD 0 - st.stage)

/-! ## Overflow weight and moments -/

/-- Overflow weight of the capped tree (scalar mirror of `loopTree`):
`0` at the terminal, `1` at an overflow leaf, the average of the two children at
a stage node, and the value of the tail child at a high-angle node. -/
def om {a b : Type} {m : ℕ} (st : LoopState a b m) : ℝ :=
  match _hg : st.gates with
  | [] => 0
  | g :: gs =>
    if st.theta = 0 then om (st.advance gs)
    else if |st.theta| ≤ 1 / 2 then
      match st.cfg.findGroup (groupOf st.theta) with
      | some q => (om ((st.consume q).advance gs) + om ((st.consume q).double)) / 2
      | none => 1
    else
      match m with
      | 0 => 1
      | 1 => 1
      | m' + 2 =>
        if ht : st.cfg.tele = st.cfg.tele - 1 + 1 then
          om ((st.teleport ht).advance gs)
        else 1
termination_by st.measure
decreasing_by
  · apply Prod.Lex.left
    simp [LoopState.advance, _hg]
  · apply Prod.Lex.left
    simp [LoopState.consume, LoopState.advance, _hg]
  · apply Prod.Lex.right
    have hne : st.theta ≠ 0 := by assumption
    have hle0 : |st.theta| ≤ 1 / 2 := by assumption
    have htheta : st.theta = (2 : ℝ) ^ st.stage * g.1 := by
      simp [LoopState.theta, _hg, correctionAngle]
    have hpos : 0 < |g.1| := by
      have : 0 < |st.theta| := abs_pos.2 hne
      rw [htheta, abs_mul, abs_of_pos (pow_pos (by norm_num) _)] at this
      nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) st.stage]
    have hle : (2 : ℝ) ^ st.stage * |g.1| ≤ 1 / 2 := by
      rw [htheta, abs_mul, abs_of_pos (pow_pos (by norm_num) st.stage)] at hle0
      exact hle0
    have hstage : st.stage ≤ groupOf g.1 := groupOf_le_of_abs_le_half hpos hle
    simp [LoopState.consume, LoopState.double, _hg]
    omega
  · apply Prod.Lex.left
    simp [LoopState.teleport, LoopState.advance, _hg]

/-- Transcript-weighted exponential moment of future requests to group `h`
(uncapped): `1` at the terminal and at every overflow leaf, `2` at a stage node
whose requested group is `h`, and the value of the tail child at a high-angle node. -/
def mgf {a b : Type} {m : ℕ} (h : ℕ) (st : LoopState a b m) : ℝ :=
  match _hg : st.gates with
  | [] => 1
  | g :: gs =>
    if st.theta = 0 then mgf h (st.advance gs)
    else if |st.theta| ≤ 1 / 2 then
      match st.cfg.findGroup (groupOf st.theta) with
      | some q => (2 : ℝ) ^ (if groupOf st.theta = h then 1 else 0) *
          (mgf h ((st.consume q).advance gs) + mgf h ((st.consume q).double)) / 2
      | none => 1
    else
      match m with
      | 0 => 1
      | 1 => 1
      | m' + 2 =>
        if ht : st.cfg.tele = st.cfg.tele - 1 + 1 then
          mgf h ((st.teleport ht).advance gs)
        else 1
termination_by st.measure
decreasing_by
  · apply Prod.Lex.left
    simp [LoopState.advance, _hg]
  · apply Prod.Lex.left
    simp [LoopState.consume, LoopState.advance, _hg]
  · apply Prod.Lex.right
    have hne : st.theta ≠ 0 := by assumption
    have hle0 : |st.theta| ≤ 1 / 2 := by assumption
    have htheta : st.theta = (2 : ℝ) ^ st.stage * g.1 := by
      simp [LoopState.theta, _hg, correctionAngle]
    have hpos : 0 < |g.1| := by
      have : 0 < |st.theta| := abs_pos.2 hne
      rw [htheta, abs_mul, abs_of_pos (pow_pos (by norm_num) _)] at this
      nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) st.stage]
    have hle : (2 : ℝ) ^ st.stage * |g.1| ≤ 1 / 2 := by
      rw [htheta, abs_mul, abs_of_pos (pow_pos (by norm_num) st.stage)] at hle0
      exact hle0
    have hstage : st.stage ≤ groupOf g.1 := groupOf_le_of_abs_le_half hpos hle
    simp [LoopState.consume, LoopState.double, _hg]
    omega
  · apply Prod.Lex.left
    simp [LoopState.teleport, LoopState.advance, _hg]

/-- Transcript-weighted exponential moment of future high-angle requests
(uncapped): `1` at the terminal and at every overflow leaf, the average of the
two children at a stage node, and twice the tail child at a high-angle node. -/
def mgfTel {a b : Type} {m : ℕ} (st : LoopState a b m) : ℝ :=
  match _hg : st.gates with
  | [] => 1
  | g :: gs =>
    if st.theta = 0 then mgfTel (st.advance gs)
    else if |st.theta| ≤ 1 / 2 then
      match st.cfg.findGroup (groupOf st.theta) with
      | some q => (mgfTel ((st.consume q).advance gs) + mgfTel ((st.consume q).double)) / 2
      | none => 1
    else
      match m with
      | 0 => 1
      | 1 => 1
      | m' + 2 =>
        if ht : st.cfg.tele = st.cfg.tele - 1 + 1 then
          2 * mgfTel ((st.teleport ht).advance gs)
        else 1
termination_by st.measure
decreasing_by
  · apply Prod.Lex.left
    simp [LoopState.advance, _hg]
  · apply Prod.Lex.left
    simp [LoopState.consume, LoopState.advance, _hg]
  · apply Prod.Lex.right
    have hne : st.theta ≠ 0 := by assumption
    have hle0 : |st.theta| ≤ 1 / 2 := by assumption
    have htheta : st.theta = (2 : ℝ) ^ st.stage * g.1 := by
      simp [LoopState.theta, _hg, correctionAngle]
    have hpos : 0 < |g.1| := by
      have : 0 < |st.theta| := abs_pos.2 hne
      rw [htheta, abs_mul, abs_of_pos (pow_pos (by norm_num) _)] at this
      nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) st.stage]
    have hle : (2 : ℝ) ^ st.stage * |g.1| ≤ 1 / 2 := by
      rw [htheta, abs_mul, abs_of_pos (pow_pos (by norm_num) st.stage)] at hle0
      exact hle0
    have hstage : st.stage ≤ groupOf g.1 := groupOf_le_of_abs_le_half hpos hle
    simp [LoopState.consume, LoopState.double, _hg]
    omega
  · apply Prod.Lex.left
    simp [LoopState.teleport, LoopState.advance, _hg]

/-! ## Defining equations of `om` -/

/-- `om` vanishes on the empty gate list. -/
theorem om_nil {a b : Type} {m : ℕ} (j : ℕ) (c : SlotCfg m) :
    om (⟨[], j, c⟩ : LoopState a b m) = 0 := by
  rw [om.eq_def]

/-- Zero requested angle: `om` passes to the tail. -/
theorem om_zero_angle {a b : Type} {m : ℕ} (st : LoopState a b m) {g : Gate a b}
    {gs : List (Gate a b)} (h0 : st.theta = 0) (h : st.gates = g :: gs) :
    om st = om (st.advance gs) := by
  rcases st with ⟨gates, stage, cfg⟩
  subst h
  rw [om.eq_def]
  dsimp only
  rw [ite_eq_left h0]

/-- Overflow leaf of a weak-angle request with no alive pair in its group. -/
theorem om_overflow_weak {a b : Type} {m : ℕ} (st : LoopState a b m) {g : Gate a b}
    {gs : List (Gate a b)} (h0 : st.theta ≠ 0) (h1 : |st.theta| ≤ 1 / 2)
    (h : st.gates = g :: gs) (hq : st.cfg.findGroup (groupOf st.theta) = none) :
    om st = 1 := by
  rcases st with ⟨gates, stage, cfg⟩
  subst h
  rw [om.eq_def]
  dsimp only
  rw [ite_eq_right h0, ite_eq_left h1, hq]

/-- Stage node of a weak-angle request: the average of the success and doubling
children at the alive pair `q`. -/
theorem om_stage {a b : Type} {m : ℕ} (st : LoopState a b m) {g : Gate a b}
    {gs : List (Gate a b)} (h0 : st.theta ≠ 0) (h1 : |st.theta| ≤ 1 / 2)
    (h : st.gates = g :: gs) {q : Fin st.cfg.k}
    (hq : st.cfg.findGroup (groupOf st.theta) = some q) :
    om st = (om ((st.consume q).advance gs) + om ((st.consume q).double)) / 2 := by
  rcases st with ⟨gates, stage, cfg⟩
  subst h
  rw [om.eq_def]
  dsimp only
  rw [ite_eq_right h0, ite_eq_left h1, hq]

/-- Overflow leaf of a high-angle request with no reserved Bell pair. -/
theorem om_overflow_tele {a b : Type} {m : ℕ} (st : LoopState a b m) {g : Gate a b}
    {gs : List (Gate a b)} (h1 : 1 / 2 < |st.theta|) (h : st.gates = g :: gs)
    (ht : st.cfg.tele = 0) : om st = 1 := by
  have h0 : st.theta ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at h1
    norm_num at h1
  have hnot : ¬ |st.theta| ≤ 1 / 2 := not_le.2 h1
  rcases st with ⟨gates, stage, cfg⟩
  subst h
  change cfg.tele = 0 at ht
  rw [om.eq_def]
  dsimp only
  rw [ite_eq_right h0, ite_eq_right hnot]
  cases m with
  | zero => rfl
  | succ m =>
    cases m with
    | zero => rfl
    | succ m =>
      have hf : ¬ (cfg.tele = cfg.tele - 1 + 1) := by rw [ht]; simp
      dsimp only
      rw [dite_eq_right hf]

/-- **D1, D6**: high-angle node with a reserved Bell pair; stated for
`st : LoopState a b (m' + 2)` without a size hypothesis, and the child advances
the gate list. -/
theorem om_highAngle {a b : Type} {m' t : ℕ} (st : LoopState a b (m' + 2)) {g : Gate a b}
    {gs : List (Gate a b)} (h1 : 1 / 2 < |st.theta|) (h : st.gates = g :: gs)
    (ht : st.cfg.tele = t + 1) : om st = om ((st.teleport ht).advance gs) := by
  have h0 : st.theta ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at h1
    norm_num at h1
  have hnot : ¬ |st.theta| ≤ 1 / 2 := not_le.2 h1
  rcases st with ⟨gates, stage, cfg⟩
  subst h
  change cfg.tele = t + 1 at ht
  have hteq : cfg.tele - 1 = t := by omega
  rw [om.eq_def]
  dsimp only
  rw [ite_eq_right h0, ite_eq_right hnot]
  rw [hteq]
  rw [dite_eq_left ht]

/-! ## Defining equations of `mgf` -/

/-- `mgf h` equals `1` on the empty gate list. -/
theorem mgf_nil {a b : Type} {m : ℕ} (h : ℕ) (j : ℕ) (c : SlotCfg m) :
    mgf h (⟨[], j, c⟩ : LoopState a b m) = 1 := by
  rw [mgf.eq_def]

/-- Zero requested angle: `mgf h` passes to the tail. -/
theorem mgf_zero_angle {a b : Type} {m : ℕ} (h : ℕ) (st : LoopState a b m) {g : Gate a b}
    {gs : List (Gate a b)} (h0 : st.theta = 0) (hg : st.gates = g :: gs) :
    mgf h st = mgf h (st.advance gs) := by
  rcases st with ⟨gates, stage, cfg⟩
  subst hg
  rw [mgf.eq_def]
  dsimp only
  rw [ite_eq_left h0]

/-- Weak-angle overflow leaf: `mgf h` equals `1`. -/
theorem mgf_overflow_weak {a b : Type} {m : ℕ} (h : ℕ) (st : LoopState a b m) {g : Gate a b}
    {gs : List (Gate a b)} (h0 : st.theta ≠ 0) (h1 : |st.theta| ≤ 1 / 2)
    (hg : st.gates = g :: gs) (hq : st.cfg.findGroup (groupOf st.theta) = none) :
    mgf h st = 1 := by
  rcases st with ⟨gates, stage, cfg⟩
  subst hg
  rw [mgf.eq_def]
  dsimp only
  rw [ite_eq_right h0, ite_eq_left h1, hq]

/-- Stage node: the weight `2` is inserted exactly when the requested group is `h`. -/
theorem mgf_stage {a b : Type} {m : ℕ} (h : ℕ) (st : LoopState a b m) {g : Gate a b}
    {gs : List (Gate a b)} (h0 : st.theta ≠ 0) (h1 : |st.theta| ≤ 1 / 2)
    (hg : st.gates = g :: gs) {q : Fin st.cfg.k}
    (hq : st.cfg.findGroup (groupOf st.theta) = some q) :
    mgf h st = (2 : ℝ) ^ (if groupOf st.theta = h then 1 else 0) *
      (mgf h ((st.consume q).advance gs) + mgf h ((st.consume q).double)) / 2 := by
  rcases st with ⟨gates, stage, cfg⟩
  subst hg
  rw [mgf.eq_def]
  dsimp only
  rw [ite_eq_right h0, ite_eq_left h1, hq]

/-- High-angle overflow leaf: `mgf h` equals `1`. -/
theorem mgf_overflow_tele {a b : Type} {m : ℕ} (h : ℕ) (st : LoopState a b m) {g : Gate a b}
    {gs : List (Gate a b)} (h1 : 1 / 2 < |st.theta|) (hg : st.gates = g :: gs)
    (ht : st.cfg.tele = 0) : mgf h st = 1 := by
  have h0 : st.theta ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at h1
    norm_num at h1
  have hnot : ¬ |st.theta| ≤ 1 / 2 := not_le.2 h1
  rcases st with ⟨gates, stage, cfg⟩
  subst hg
  change cfg.tele = 0 at ht
  rw [mgf.eq_def]
  dsimp only
  rw [ite_eq_right h0, ite_eq_right hnot]
  cases m with
  | zero => rfl
  | succ m =>
    cases m with
    | zero => rfl
    | succ m =>
      have hf : ¬ (cfg.tele = cfg.tele - 1 + 1) := by rw [ht]; simp
      dsimp only
      rw [dite_eq_right hf]

/-- High-angle node: `mgf h` passes to the advanced tail child. -/
theorem mgf_highAngle {a b : Type} {m' t : ℕ} (h : ℕ) (st : LoopState a b (m' + 2))
    {g : Gate a b} {gs : List (Gate a b)} (h1 : 1 / 2 < |st.theta|)
    (hg : st.gates = g :: gs) (ht : st.cfg.tele = t + 1) :
    mgf h st = mgf h ((st.teleport ht).advance gs) := by
  have h0 : st.theta ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at h1
    norm_num at h1
  have hnot : ¬ |st.theta| ≤ 1 / 2 := not_le.2 h1
  rcases st with ⟨gates, stage, cfg⟩
  subst hg
  change cfg.tele = t + 1 at ht
  have hteq : cfg.tele - 1 = t := by omega
  rw [mgf.eq_def]
  dsimp only
  rw [ite_eq_right h0, ite_eq_right hnot]
  rw [hteq]
  rw [dite_eq_left ht]

/-! ## Defining equations of `mgfTel` -/

/-- `mgfTel` equals `1` on the empty gate list. -/
theorem mgfTel_nil {a b : Type} {m : ℕ} (j : ℕ) (c : SlotCfg m) :
    mgfTel (⟨[], j, c⟩ : LoopState a b m) = 1 := by
  rw [mgfTel.eq_def]

/-- Zero requested angle: `mgfTel` passes to the tail. -/
theorem mgfTel_zero_angle {a b : Type} {m : ℕ} (st : LoopState a b m) {g : Gate a b}
    {gs : List (Gate a b)} (h0 : st.theta = 0) (hg : st.gates = g :: gs) :
    mgfTel st = mgfTel (st.advance gs) := by
  rcases st with ⟨gates, stage, cfg⟩
  subst hg
  rw [mgfTel.eq_def]
  dsimp only
  rw [ite_eq_left h0]

/-- Weak-angle overflow leaf: `mgfTel` equals `1`. -/
theorem mgfTel_overflow_weak {a b : Type} {m : ℕ} (st : LoopState a b m) {g : Gate a b}
    {gs : List (Gate a b)} (h0 : st.theta ≠ 0) (h1 : |st.theta| ≤ 1 / 2)
    (hg : st.gates = g :: gs) (hq : st.cfg.findGroup (groupOf st.theta) = none) :
    mgfTel st = 1 := by
  rcases st with ⟨gates, stage, cfg⟩
  subst hg
  rw [mgfTel.eq_def]
  dsimp only
  rw [ite_eq_right h0, ite_eq_left h1, hq]

/-- Stage node: `mgfTel` is the average of its success and doubling children. -/
theorem mgfTel_stage {a b : Type} {m : ℕ} (st : LoopState a b m) {g : Gate a b}
    {gs : List (Gate a b)} (h0 : st.theta ≠ 0) (h1 : |st.theta| ≤ 1 / 2)
    (hg : st.gates = g :: gs) {q : Fin st.cfg.k}
    (hq : st.cfg.findGroup (groupOf st.theta) = some q) :
    mgfTel st = (mgfTel ((st.consume q).advance gs) + mgfTel ((st.consume q).double)) / 2 := by
  rcases st with ⟨gates, stage, cfg⟩
  subst hg
  rw [mgfTel.eq_def]
  dsimp only
  rw [ite_eq_right h0, ite_eq_left h1, hq]

/-- High-angle overflow leaf: `mgfTel` equals `1`. -/
theorem mgfTel_overflow_tele {a b : Type} {m : ℕ} (st : LoopState a b m) {g : Gate a b}
    {gs : List (Gate a b)} (h1 : 1 / 2 < |st.theta|) (hg : st.gates = g :: gs)
    (ht : st.cfg.tele = 0) : mgfTel st = 1 := by
  have h0 : st.theta ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at h1
    norm_num at h1
  have hnot : ¬ |st.theta| ≤ 1 / 2 := not_le.2 h1
  rcases st with ⟨gates, stage, cfg⟩
  subst hg
  change cfg.tele = 0 at ht
  rw [mgfTel.eq_def]
  dsimp only
  rw [ite_eq_right h0, ite_eq_right hnot]
  cases m with
  | zero => rfl
  | succ m =>
    cases m with
    | zero => rfl
    | succ m =>
      have hf : ¬ (cfg.tele = cfg.tele - 1 + 1) := by rw [ht]; simp
      dsimp only
      rw [dite_eq_right hf]

/-- High-angle node: `mgfTel` is twice its advanced tail child. -/
theorem mgfTel_highAngle {a b : Type} {m' t : ℕ} (st : LoopState a b (m' + 2))
    {g : Gate a b} {gs : List (Gate a b)} (h1 : 1 / 2 < |st.theta|)
    (hg : st.gates = g :: gs) (ht : st.cfg.tele = t + 1) :
    mgfTel st = 2 * mgfTel ((st.teleport ht).advance gs) := by
  have h0 : st.theta ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at h1
    norm_num at h1
  have hnot : ¬ |st.theta| ≤ 1 / 2 := not_le.2 h1
  rcases st with ⟨gates, stage, cfg⟩
  subst hg
  change cfg.tele = t + 1 at ht
  have hteq : cfg.tele - 1 = t := by omega
  rw [mgfTel.eq_def]
  dsimp only
  rw [ite_eq_right h0, ite_eq_right hnot]
  rw [hteq]
  rw [dite_eq_left ht]

/-! ## Lower bounds of the moments -/

/-- `mgf h` is at least `1` in every state. -/
theorem one_le_mgf {a b : Type} {m : ℕ} (h : ℕ) (st : LoopState a b m) : 1 ≤ mgf h st := by
  apply mgf.induct (fun _ st => 1 ≤ mgf h st)
  · intro m st hg
    rcases st with ⟨gates, stage, cfg⟩
    subst hg
    rw [mgf_nil h stage cfg]
  · intro m st g gs hg h0 ih
    rw [mgf_zero_angle h st h0 hg]
    exact ih
  · intro m st g gs hg hne hle q hq ih1 ih2
    rw [mgf_stage h st hne hle hg hq]
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (if groupOf st.theta = h then 1 else 0) := by
      split_ifs <;> norm_num
    have hsum : (2 : ℝ) ≤
        mgf h ((st.consume q).advance gs) + mgf h ((st.consume q).double) := by
      linarith
    have hk : (0 : ℝ) ≤ (2 : ℝ) ^ (if groupOf st.theta = h then 1 else 0) := by linarith
    nlinarith [mul_le_mul hpow hsum (by norm_num : (0 : ℝ) ≤ 2) (by linarith)]
  · intro m st g gs hg hne hle hq
    rw [mgf_overflow_weak h st hne hle hg hq]
  · intro g gs st hne hnotle hg
    have ht : st.cfg.tele = 0 := by
      have := st.cfg.hfit
      omega
    rw [mgf_overflow_tele h st (not_le.1 hnotle) hg ht]
  · intro g gs st hne hnotle hg
    have ht : st.cfg.tele = 0 := by
      have := st.cfg.hfit
      omega
    rw [mgf_overflow_tele h st (not_le.1 hnotle) hg ht]
  · intro g gs m' st hne hnotle hg ht ih
    change st.cfg.tele = st.cfg.tele - 1 + 1 at ht
    have h1 : 1 / 2 < |st.theta| := not_le.1 hnotle
    rw [mgf_highAngle h st h1 hg ht]
    exact ih
  · intro g gs m' st hne hnotle hg hf
    change ¬ (st.cfg.tele = st.cfg.tele - 1 + 1) at hf
    have ht : st.cfg.tele = 0 := by
      cases htel : st.cfg.tele with
      | zero => rfl
      | succ t =>
        exfalso
        apply hf
        rw [htel]
        rfl
    rw [mgf_overflow_tele h st (not_le.1 hnotle) hg ht]

/-- `mgfTel` is at least `1` in every state. -/
theorem one_le_mgfTel {a b : Type} {m : ℕ} (st : LoopState a b m) : 1 ≤ mgfTel st := by
  apply mgfTel.induct (fun _ st => 1 ≤ mgfTel st)
  · intro m st hg
    rcases st with ⟨gates, stage, cfg⟩
    subst hg
    rw [mgfTel_nil stage cfg]
  · intro m st g gs hg h0 ih
    rw [mgfTel_zero_angle st h0 hg]
    exact ih
  · intro m st g gs hg hne hle q hq ih1 ih2
    rw [mgfTel_stage st hne hle hg hq]
    linarith
  · intro m st g gs hg hne hle hq
    rw [mgfTel_overflow_weak st hne hle hg hq]
  · intro g gs st hne hnotle hg
    have ht : st.cfg.tele = 0 := by
      have := st.cfg.hfit
      omega
    rw [mgfTel_overflow_tele st (not_le.1 hnotle) hg ht]
  · intro g gs st hne hnotle hg
    have ht : st.cfg.tele = 0 := by
      have := st.cfg.hfit
      omega
    rw [mgfTel_overflow_tele st (not_le.1 hnotle) hg ht]
  · intro g gs m' st hne hnotle hg ht ih
    change st.cfg.tele = st.cfg.tele - 1 + 1 at ht
    have h1 : 1 / 2 < |st.theta| := not_le.1 hnotle
    change 1 ≤ mgfTel ((st.teleport ht).advance gs) at ih
    rw [mgfTel_highAngle st h1 hg ht]
    linarith
  · intro g gs m' st hne hnotle hg hf
    change ¬ (st.cfg.tele = st.cfg.tele - 1 + 1) at hf
    have ht : st.cfg.tele = 0 := by
      cases htel : st.cfg.tele with
      | zero => rfl
      | succ t =>
        exfalso
        apply hf
        rw [htel]
        rfl
    rw [mgfTel_overflow_tele st (not_le.1 hnotle) hg ht]

/-! ## Root configuration and root state -/

/-- Root register size: the physical budget `⌈C3 · M⌉₊` or the virtual slots
reserved for teleportation and the stock list, whichever is larger. -/
def rootSize {a b : Type} (M : ℝ) (gates : List (Gate a b)) : ℕ :=
  max ⌈C3 * M⌉₊ (2 * teleReserve M + (stockList M gates).length)

/-- Root configuration: `teleReserve M` two-Bell-pair units, then the stock list
of reserved weak pairs, with padding slots dead. -/
def rootCfg {a b : Type} (M : ℝ) (gates : List (Gate a b)) : SlotCfg (rootSize M gates) where
  tele := teleReserve M
  k := (stockList M gates).length
  ang := fun i => (1 / 2 : ℝ) ^ ((stockList M gates).get i)
  pos := ⟨fun i => ⟨2 * teleReserve M + i.val, by
      have hi : i.val < (stockList M gates).length := i.isLt
      exact lt_of_lt_of_le (by omega) (le_max_right _ _)⟩, fun i j h => by
    apply Fin.ext
    have hv : 2 * teleReserve M + i.val = 2 * teleReserve M + j.val := congrArg Fin.val h
    omega⟩
  hpos := fun i => Nat.le_add_right (2 * teleReserve M) i.val
  hfit := le_max_right _ _

/-- The number of positions of a list carrying the value `h` is its `List.count`. -/
private lemma card_filter_get_eq_count (l : List ℕ) (h : ℕ) :
    (Finset.univ.filter (fun i : Fin l.length => l.get i = h)).card = l.count h :=
  Fin.card_filter_univ_eq_vector_get_eq_count h ⟨l, rfl⟩

/-- The number of alive pairs of group `h` in the root configuration equals the
reservation `reserve M h`, for `1 ≤ h ≤ hmax gates`. -/
theorem rootCfg_alive {a b : Type} (M : ℝ) (gates : List (Gate a b)) (hM : 0 < M) {h : ℕ}
    (hh : 1 ≤ h) (hH : h ≤ hmax gates) : (rootCfg M gates).alive h = reserve M h := by
  by_cases hMpos : 0 < M
  · change (Finset.univ.filter (fun i : Fin (stockList M gates).length =>
        (1 / 2 : ℝ) ^ ((stockList M gates).get i) = (1 / 2 : ℝ) ^ h)).card = reserve M h
    have hfilter : (Finset.univ.filter (fun i : Fin (stockList M gates).length =>
          (1 / 2 : ℝ) ^ ((stockList M gates).get i) = (1 / 2 : ℝ) ^ h)) =
          (Finset.univ.filter (fun i : Fin (stockList M gates).length =>
            (stockList M gates).get i = h)) := by
      apply Finset.ext
      intro i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (pow_right_injective₀ (show (0 : ℝ) < 1 / 2 by norm_num)
        (show (1 / 2 : ℝ) ≠ 1 by norm_num)).eq_iff
    rw [hfilter]
    exact (card_filter_get_eq_count (stockList M gates) h).trans
      (stockList_count M gates hh hH)
  · exact absurd hM hMpos

/-- The root configuration reserves `teleReserve M` Bell-pair units. -/
theorem rootCfg_tele {a b : Type} (M : ℝ) (gates : List (Gate a b)) :
    (rootCfg M gates).tele = teleReserve M := rfl

/-- The root loop state: the full gate list at stage `0` with the root configuration. -/
def rootState {a b : Type} (M : ℝ) (gates : List (Gate a b)) :
    LoopState a b (rootSize M gates) := ⟨gates, 0, rootCfg M gates⟩

/-- At the root the ideal unitary is the product of all gates. -/
theorem rootState_idealUnitary {a b : Type} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (M : ℝ) (gates : List (Gate a b)) :
    (rootState M gates).idealUnitary = gateProduct gates := by
  cases gates with
  | nil => rfl
  | cons g gs => simp [rootState, LoopState.idealUnitary, gateProduct, correctionAngle]

end

end Decoupling.LOCC
