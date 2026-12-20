import Decoupling.LOCC.SignCorrectionSlot

/-!
Regression checks for the slot model, group arithmetic and deterministic
sign-correction stock. The named-argument check for `request_prob_le` is an
interface regression test: the public hypothesis is called `hh`.
-/

open scoped BigOperators ComplexOrder MatrixOrder Matrix
open QIT

namespace Decoupling.LOCC

noncomputable section

#check C1'
#check C2
#check C3
#check m0
#check reserve
#check teleReserve
#check Slot
#check bellAmp
#check deadAmp
#check bellAmp_00
#check bellAmp_11
#check bellAmp_01
#check bellAmp_10
#check deadAmp_00
#check bellAmp_eq
#check SlotCfg
#check SlotCfg.loc
#check SlotCfg.amp
#check SlotCfg.loc_pos
#check SlotCfg.amp_normSq_sum
#check SlotCfg.pure
#check SlotCfg.consume
#check SlotCfg.withAngle
#check SlotCfg.teleport
#check SlotCfg.alive
#check SlotCfg.loc_consume_of_ne
#check SlotCfg.loc_consume_pos
#check SlotCfg.consume_alive
#check SlotCfg.withAngle_alive_sub
#check SlotCfg.withAngle_alive
#check SlotCfg.teleport_alive
#check slotSplit
#check slotSplitTwo
#check shiftTwo
#check shiftTwo_val
#check shiftTwo_ne_zero
#check shiftTwo_ne_one
#check SlotCfg.amp_split
#check SlotCfg.amp_split_withAngle
#check SlotCfg.amp_teleport
#check bellResource_two_eq
#check groupOf
#check groupOf_spec
#check groupOf_zero
#check groupOf_pos
#check groupOf_doubling
#check groupOf_le_of_abs_le_half
#check request_prob_le
#check tele_request_prob_le
#check hmax
#check hmax_spec
#check stockList
#check stockList_count
#check stockList_count_of_gt
#check SlotCfg.findGroup
#check SlotCfg.findGroup_some
#check SlotCfg.findGroup_none

/-- The normalized stock amplitude, restated verbatim. -/
example {m : ℕ} (c : SlotCfg m) : ∑ ss, Complex.normSq (c.amp ss) = 1 :=
  SlotCfg.amp_normSq_sum c

/-- Consumption removes exactly one member of the specified angle group. -/
example {m : ℕ} (c : SlotCfg m) (q : Fin c.k) (h : ℕ) :
    (c.consume q).alive h = c.alive h - if c.ang q = (1 / 2) ^ h then 1 else 0 :=
  SlotCfg.consume_alive c q h

/-- The exact angle-update law requires only the new-angle hypothesis. -/
example {m : ℕ} (c : SlotCfg m) (q : Fin c.k) (θ : ℝ) (h : ℕ)
    (hθ : θ ≠ (1 / 2 : ℝ) ^ h) :
    (c.withAngle q θ).alive h = c.alive h - if c.ang q = (1 / 2 : ℝ) ^ h then 1 else 0 :=
  SlotCfg.withAngle_alive_sub c q θ h hθ

/-- The unchanged-count corollary retains its old-angle hypothesis. -/
example {m : ℕ} (c : SlotCfg m) (q : Fin c.k) (θ : ℝ) (h : ℕ)
    (hθ : θ ≠ (1 / 2 : ℝ) ^ h) (hq : c.ang q ≠ (1 / 2 : ℝ) ^ h) :
    (c.withAngle q θ).alive h = c.alive h :=
  SlotCfg.withAngle_alive c q θ h hθ hq

/-- Teleportation removes the two leading Bell amplitudes. -/
example {m' t : ℕ} (c : SlotCfg (m' + 2)) (ht : c.tele = t + 1) (s s' : Slot (m' + 2)) :
    c.amp (s, s') = bellAmp (s 0, s' 0) * bellAmp (s 1, s' 1) *
      (c.teleport ht).amp (fun i => s (shiftTwo m' i), fun i => s' (shiftTwo m' i)) :=
  SlotCfg.amp_teleport c ht s s'

/-- The two-Bell resource pairs corresponding wires across the laboratories. -/
example (R : Type) [Fintype R] [DecidableEq R] (X : CMatrix R) :
    Matrix.kronecker X (bellResource 2).matrix =
      (Matrix.kronecker X (rankOneMatrix fun bb =>
        bellAmp (bb.1.1, bb.2.1) * bellAmp (bb.1.2, bb.2.2))).submatrix
        ((Equiv.refl R).prodCongr (twoBellHalfEquiv.prodCongr twoBellHalfEquiv))
        ((Equiv.refl R).prodCongr (twoBellHalfEquiv.prodCongr twoBellHalfEquiv)) :=
  bellResource_two_eq R X

/-- The bounded group specification, restated verbatim. -/
example {θ : ℝ} (h0 : 0 < |θ|) (h1 : |θ| ≤ 1) :
    (1 / 2) ^ (groupOf θ + 1) < |θ| ∧ |θ| ≤ (1 / 2) ^ groupOf θ :=
  groupOf_spec h0 h1

/-- Regression: clients can use the brief's named hypothesis `hh`. -/
example {x : ℝ} (h0 : 0 < |x|) (h1 : |x| ≤ 1 / 2) {h : ℕ} (hh : 1 ≤ h)
    (hxh : h ≤ groupOf x) :
    ((2 : ℝ) ^ (groupOf x - h))⁻¹ ≤ (2 : ℝ) ^ (h + 1) * |x| :=
  request_prob_le (x := x) (h0 := h0) (h1 := h1) (h := h) (hh := hh) (hxh := hxh)

/-- The deterministic stock count, restated verbatim. -/
example {a b : Type} (M : ℝ) (gates : List (Gate a b)) {h : ℕ}
    (hh : 1 ≤ h) (hH : h ≤ hmax gates) : (stockList M gates).count h = reserve M h :=
  stockList_count M gates hh hH

example : reserve 1 0 = 400 := by norm_num [reserve, C1']
example : reserve 1 1 = 800 := by norm_num [reserve, C1']
example : reserve 1 2 = 1600 := by norm_num [reserve, C1']
example : reserve 1 4 = 6400 := by norm_num [reserve, C1']
example : teleReserve 1 = 400 := by norm_num [teleReserve, C1']

example : bellAmp (0, 0) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := bellAmp_00
example : bellAmp (0, 1) = 0 := bellAmp_01
example (m' : ℕ) (i : Fin m') : (shiftTwo m' i).val = i.val + 2 := shiftTwo_val m' i

end

end Decoupling.LOCC
