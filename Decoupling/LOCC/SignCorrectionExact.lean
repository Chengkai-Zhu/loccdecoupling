import Decoupling.LOCC.SignCorrectionNielsen
import Decoupling.LOCC.ResourceComposition
import Decoupling.LOCC.SignCorrectionLoop

/-!
# Exact sign correction for one rotation

For a single gate, doubling visits each dyadic group at most once. One weak
pair per group and a single two-pair teleportation reserve therefore suffice
on every path. The protocol below runs the same adaptive tree as the list
simulation, with this smaller stock prepared exactly.
-/

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

/-- An attempted weak stage has index strictly below the initial dyadic group.
Stage indices start at zero. -/
theorem weak_stage_lt_groupOf {x : ℝ} (hx : x ≠ 0) {j : ℕ}
    (hj : |correctionAngle j x| ≤ 1 / 2) : j < groupOf x := by
  rw [correctionAngle, abs_mul, abs_of_pos (pow_pos (by norm_num) j)] at hj
  have hsmall : |x| ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_right (one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num)
      (n := j)) (abs_nonneg x)
    rw [one_mul] at h
    exact h.trans hj
  have hs := (groupOf_spec (abs_pos.mpr hx) (hsmall.trans (by norm_num))).1
  by_contra! h
  have hlt : (1 / 2 : ℝ) ^ (j + 1) < |x| :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.succ_le_succ h)) hs
  have hc := (mul_lt_mul_of_pos_left hlt (pow_pos (by norm_num : (0 : ℝ) < 2) j)).trans_le hj
  rw [pow_succ, ← mul_assoc, ← mul_pow] at hc
  norm_num at hc

/-- Upper bound on the number of weak stages, including the cutoff angle itself. -/
theorem groupOf_le_ceil_log {x : ℝ} (hx : x ≠ 0) :
    groupOf x ≤ ⌈Real.logb 2 (1 / (2 * |x|))⌉₊ + 1 := by
  apply Nat.floor_le_of_le
  rw [show 1 / |x| = 1 / (2 * |x|) * 2 by ring,
    Real.logb_mul (by positivity) (by norm_num), Real.logb_self_eq_one (by norm_num)]
  push_cast
  exact add_le_add_left (Nat.le_ceil _) _

namespace SingleRotation

/-- The first two slots are Bell pairs. The others contain one weak pair
for each group from 1 to m. -/
def stock (m : ℕ) : SlotCfg (m + 2) where
  tele := 1
  k := m
  ang i := (1 / 2 : ℝ) ^ (i.val + 1)
  pos := ⟨fun i ↦ ⟨i.val + 2, by omega⟩, fun _ _ h ↦
    Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))⟩
  hpos := by intro i; change 2 * 1 ≤ i.val + 2; omega
  hfit := by omega

theorem stock_alive {h m : ℕ} (hh : 1 ≤ h) (hm : h ≤ m) :
    0 < (stock m).alive h := by
  apply Finset.card_pos.mpr
  refine ⟨⟨h - 1, by change h - 1 < m; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  change (1 / 2 : ℝ) ^ (h - 1 + 1) = _
  rw [Nat.sub_add_cancel hh]

private theorem double_drop {x : ℝ} (hx : x ≠ 0) (hx' : |x| ≤ 1 / 2) :
    groupOf (2 * x) < groupOf x := by
  have hs := (groupOf_spec (abs_pos.mpr hx) (hx'.trans (by norm_num))).1
  have ht := (groupOf_spec (θ := 2 * x) (abs_pos.mpr (by positivity))
    (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)).2
  rw [pow_succ] at hs
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht
  by_contra! h
  have hp : (1 / 2 : ℝ) ^ groupOf (2 * x) ≤ (1 / 2 : ℝ) ^ groupOf x :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  linarith

variable {a b : Type}

/-- No overflow can occur from a singleton while the lower groups remain
available. A wrong sign moves to a strictly smaller group. -/
theorem om_eq_zero {m : ℕ} (st : LoopState a b (m + 2)) {g : Gate a b}
    (hg : st.gates = [g]) (ht : st.cfg.tele = 1)
    (hav : ∀ h, 1 ≤ h → h ≤ groupOf st.theta → 0 < st.cfg.alive h) :
    om st = 0 := by
  by_cases hzero : st.theta = 0
  · rw [om_zero_angle st hzero hg]
    exact om_nil _ _
  rcases le_or_gt |st.theta| (1 / 2) with hsmall | hbig
  · have hd : (st.double).theta = 2 * st.theta := by
      simp [LoopState.double, LoopState.theta, hg, correctionAngle, pow_succ]
      ring
    have hdec := double_drop hzero hsmall
    cases hq : st.cfg.findGroup (groupOf st.theta) with
    | none =>
      obtain ⟨i, hi⟩ := Finset.card_pos.mp
        (hav _ (groupOf_pos (abs_pos.mpr hzero) hsmall) le_rfl)
      exact (SlotCfg.findGroup_none hq i (Finset.mem_filter.mp hi).2).elim
    | some q =>
      have hθ : (st.consume q).double.theta = 2 * st.theta := hd
      have hchild : om (st.consume q).double = 0 := by
        refine om_eq_zero _ (g := g) hg ht ?_
        intro h hh hle
        rw [hθ] at hle
        have hlt := hle.trans_lt hdec
        change 0 < (st.cfg.consume q).alive h
        rw [SlotCfg.consume_alive, SlotCfg.findGroup_some hq,
          ite_eq_right (show (1 / 2 : ℝ) ^ groupOf st.theta ≠ (1 / 2 : ℝ) ^ h from
            (pow_right_strictAnti₀ (by norm_num) (by norm_num) hlt).ne), Nat.sub_zero]
        exact hav h hh hlt.le
      rw [om_stage st hzero hsmall hg hq, hchild,
        show om ((st.consume q).advance []) = 0 from om_nil _ _]
      norm_num
  · rw [om_highAngle st hbig hg (t := 0) ht]
    exact om_nil _ _
termination_by groupOf st.theta
decreasing_by
  rw [hθ]
  exact hdec

/-- Prepare the exact stock with one physical Bell pair per slot. -/
theorem exists_stock_protocol (m : ℕ) :
    ∃ P : MultiRoundLOCC (BellHalf (m + 2)) (BellHalf (m + 2))
        (Slot (m + 2)) (Slot (m + 2)),
      P.maxBellCost = 0 ∧ P.realization.applyState (bellResource (m + 2)) =
        (stock m).pure.state := by
  have hr : (stock m).pure.amplitudeMatrix.rank ≤ 2 ^ (m + 2) := by
    simpa [Slot, Fintype.card_fun] using (stock m).pure.amplitudeMatrix.rank_le_card_width
  have hm := bell_schmidtMajorizedBy_of_rank _ _ hr
  obtain ⟨P, hp, he⟩ := (nielsen_pureStateMajorization_iff _ _).mpr hm
  exact ⟨P, hp, by rw [bellResource_eq_bellPureVector, he]⟩

end SingleRotation

/-- A single gate is exact on every finite reference. The Bell input pays
for one pair per possible weak stage and the two-pair high-angle branch. -/
theorem exists_exact_sign_correction {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (x : ℝ) (A : CMatrix a) (B : CMatrix b)
    (hA : A.IsHermitian) (hA2 : A * A = 1) (hB : B.IsHermitian) (hB2 : B * B = 1) :
    ∃ P : MultiRoundLOCC (a × BellHalf (groupOf x + 2)) (b × BellHalf (groupOf x + 2)) a b,
      P.maxBellCost = 0 ∧
      ∀ (r : Type) [Fintype r] [DecidableEq r] (τ : State (r × (a × b))),
        ((Channel.idChannel r).prod (effectiveChannel (groupOf x + 2) P)).map τ.matrix =
          Matrix.kronecker (1 : CMatrix r) (rotationGate x A B) * τ.matrix *
            (Matrix.kronecker (1 : CMatrix r) (rotationGate x A B))ᴴ := by
  by_cases hn : Nonempty (a × b)
  · have : Nonempty a := hn.map Prod.fst
    have : Nonempty b := hn.map Prod.snd
    let st : LoopState a b (groupOf x + 2) := ⟨[(x,A,B)], 0, SingleRotation.stock (groupOf x)⟩
    have hinv : ∀ g ∈ st.gates, g.2.1.IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
        g.2.2.IsHermitian ∧ g.2.2 * g.2.2 = 1 := by
      intro g hg
      obtain rfl : g = (x,A,B) := List.mem_singleton.mp hg
      exact ⟨hA, hA2, hB, hB2⟩
    have ho : om st = 0 := by
      refine SingleRotation.om_eq_zero st (g := (x,A,B)) rfl rfl ?_
      rw [show st.theta = x by simp [st, LoopState.theta, correctionAngle]]
      exact fun _ hh hm ↦ SingleRotation.stock_alive hh hm
    have hu : st.idealUnitary = rotationGate x A B := by
      simp [st, LoopState.idealUnitary, correctionAngle, gateProduct]
    obtain ⟨P, hp, he⟩ := SingleRotation.exists_stock_protocol (groupOf x)
    refine ⟨(P.onResource a b).seq' (loopTree st hinv), ?_, fun r _ _ τ ↦ ?_⟩
    · apply Nat.eq_zero_of_le_zero
      apply ((P.onResource a b).seq'_maxBellCost_le _).trans
      rw [MultiRoundLOCC.onResource_cost, hp, loopTree_maxBellCost]
    rw [run_prepared_resource, he]
    change ((Channel.idChannel r).prod (loopTree st hinv).realization).map
      (inOf τ.matrix st.cfg.pure.state.matrix) = _
    rw [loopTree_closedForm, ho, hu]
    simp
  exact ⟨identityProtocol _, rfl, fun _ _ _ τ ↦ (hn (τ.nonempty.map Prod.snd)).elim⟩

end
end Decoupling.LOCC
