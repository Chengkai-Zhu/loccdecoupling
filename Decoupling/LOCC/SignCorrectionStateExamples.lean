import Decoupling.LOCC.SignCorrectionState

/-!
Regression checks for the loop state, overflow weight, moments and root
configuration of the adaptive sign-correction construction. The `#check` lines
pin the public interface, the `example` blocks restate the principal signatures
and the `#print axioms` lines record the logical footprint of the main results.
-/

open scoped BigOperators ComplexOrder MatrixOrder Matrix
open QIT

namespace Decoupling.LOCC

noncomputable section

#check LoopState
#check LoopState.theta
#check LoopState.advance
#check LoopState.double
#check LoopState.consume
#check LoopState.teleport
#check LoopState.idealUnitary
#check LoopState.measure
#check om
#check mgf
#check mgfTel
#check om_nil
#check om_zero_angle
#check om_overflow_weak
#check om_stage
#check om_overflow_tele
#check om_highAngle
#check mgf_nil
#check mgf_zero_angle
#check mgf_overflow_weak
#check mgf_stage
#check mgf_overflow_tele
#check mgf_highAngle
#check mgfTel_nil
#check mgfTel_zero_angle
#check mgfTel_overflow_weak
#check mgfTel_stage
#check mgfTel_overflow_tele
#check mgfTel_highAngle
#check one_le_mgf
#check one_le_mgfTel
#check rootSize
#check rootCfg
#check rootCfg_alive
#check rootCfg_tele
#check rootState
#check rootState_idealUnitary

/-- The four state transitions are total functions on the indexed state type. -/
example {a b : Type} {m : ℕ} (st : LoopState a b m) (gs : List (Gate a b))
    (q : Fin st.cfg.k) : LoopState a b m :=
  ((st.advance gs).double).consume q

/-- `om` vanishes on the terminal state. -/
example {a b : Type} {m : ℕ} (j : ℕ) (c : SlotCfg m) :
    om (⟨[], j, c⟩ : LoopState a b m) = 0 :=
  om_nil j c

/-- The high-angle equation carries the advanced tail child. -/
example {a b : Type} {m' t : ℕ} (st : LoopState a b (m' + 2)) {g : Gate a b}
    {gs : List (Gate a b)} (h1 : 1 / 2 < |st.theta|) (h : st.gates = g :: gs)
    (ht : st.cfg.tele = t + 1) :
    om st = om ((st.teleport ht).advance gs) :=
  om_highAngle st h1 h ht

/-- The stage equation of `mgf` with the group indicator exponent. -/
example {a b : Type} {m : ℕ} (h : ℕ) (st : LoopState a b m) {g : Gate a b}
    {gs : List (Gate a b)} (h0 : st.theta ≠ 0) (h1 : |st.theta| ≤ 1 / 2)
    (hg : st.gates = g :: gs) {q : Fin st.cfg.k}
    (hq : st.cfg.findGroup (groupOf st.theta) = some q) :
    mgf h st = (2 : ℝ) ^ (if groupOf st.theta = h then 1 else 0) *
      (mgf h ((st.consume q).advance gs) + mgf h ((st.consume q).double)) / 2 :=
  mgf_stage h st h0 h1 hg hq

/-- The high-angle equation of `mgfTel` inserts the factor `2`. -/
example {a b : Type} {m' t : ℕ} (st : LoopState a b (m' + 2)) {g : Gate a b}
    {gs : List (Gate a b)} (h1 : 1 / 2 < |st.theta|) (hg : st.gates = g :: gs)
    (ht : st.cfg.tele = t + 1) :
    mgfTel st = 2 * mgfTel ((st.teleport ht).advance gs) :=
  mgfTel_highAngle st h1 hg ht

/-- Both moments are bounded below by one in every state. -/
example {a b : Type} {m : ℕ} (h : ℕ) (st : LoopState a b m) : 1 ≤ mgf h st :=
  one_le_mgf h st

example {a b : Type} {m : ℕ} (st : LoopState a b m) : 1 ≤ mgfTel st :=
  one_le_mgfTel st

/-- The root state has full gate list at stage zero. -/
example {a b : Type} (M : ℝ) (gates : List (Gate a b)) :
    (rootState M gates).gates = gates ∧ (rootState M gates).stage = 0 :=
  ⟨rfl, rfl⟩

/-- The root configuration reserves `teleReserve M` Bell-pair units. -/
example {a b : Type} (M : ℝ) (gates : List (Gate a b)) :
    (rootCfg M gates).tele = teleReserve M :=
  rootCfg_tele M gates

/-- The root alive count matches the reservation for every occurring group. -/
example {a b : Type} (M : ℝ) (gates : List (Gate a b)) (hM : 0 < M) {h : ℕ}
    (hh : 1 ≤ h) (hH : h ≤ hmax gates) :
    (rootCfg M gates).alive h = reserve M h :=
  rootCfg_alive M gates hM hh hH

/-- At the root the ideal unitary is the gate product. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (M : ℝ) (gates : List (Gate a b)) :
    (rootState M gates).idealUnitary = gateProduct gates :=
  rootState_idealUnitary M gates

#print axioms om_highAngle
#print axioms mgf_highAngle
#print axioms mgfTel_highAngle
#print axioms one_le_mgf
#print axioms one_le_mgfTel
#print axioms rootCfg_alive
#print axioms rootState_idealUnitary

end

end Decoupling.LOCC
