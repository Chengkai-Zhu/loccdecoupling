import Decoupling.LOCC.SignCorrectionState
import Decoupling.LOCC.SignCorrectionStock
import Decoupling.LOCC.FlaggedInput
import Decoupling.LOCC.AppendMatrix

/-!
# Weak stock and Bell halves in the root register

The two local maps append independent zero padding and put the physical Bell
qubits first, followed by the weak stock and finally padding. The number of
padding wires may be positive even for an empty gate list. The identification
is first proved on amplitudes and then on the output of the local channels.
-/

open QIT

namespace Decoupling.LOCC.WeakStock

noncomputable section

/-- All qubits of a local padding register are in the computational zero state. -/
def zeroPad (d : ℕ) : PureVector (Slot d) where
  amp x := if x = 0 then 1 else 0
  trace_rankOne_eq_one := by
    rw [rankOneMatrix_trace]
    simp [dotProduct]

private theorem dead_prod {d : ℕ} (x y : Slot d) :
    ∏ i, deadAmp (x i, y i) = (zeroPad d).amp x * (zeroPad d).amp y := by
  by_cases hx : x = 0
  · subst x
    by_cases hy : y = 0
    · subst y
      simp [zeroPad]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    have h : y i ≠ 0 := hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [deadAmp, h])]
    simp [zeroPad, hy]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have h : x i ≠ 0 := hi
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [deadAmp, h])]
  simp [zeroPad, hx]

private theorem sqrt_two_pow (t : ℕ) :
    Real.sqrt ((2 : ℝ) ^ t) = Real.sqrt 2 ^ t := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

theorem bell_prod {t : ℕ} (x y : BellHalf t) :
    ∏ i, bellAmp (tensorPowerEquiv t x i, tensorPowerEquiv t y i) =
      (bellPureVector t).amp (x, y) := by
  simp only [bellAmp_eq, bellPureVector, PureVector.maximallyEntangled_amp,
    Equiv.refl_apply]
  by_cases he : x = y
  · subst y
    simp [tensorPower_card, sqrt_two_pow]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp ((tensorPowerEquiv t).injective.ne he)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]
    simp [he]

section Wires

variable {t k m : ℕ} (fit : t + k ≤ m)

/-- The three disjoint index ranges are Bell, weak, and padding. -/
private def wireIndex (fit : t + k ≤ m) : (Fin t ⊕ Fin k) ⊕ Fin (m - (t + k)) ≃ Fin m :=
  ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv).trans
    (finCongr (Nat.add_sub_of_le fit))

private def pack (fit : t + k ≤ m) : (Slot k × BellHalf t) × Slot (m - (t + k)) ≃ Slot m :=
  (((Equiv.prodCongr
    (((Equiv.prodComm (Slot k) (BellHalf t)).trans
      (Equiv.prodCongr (tensorPowerEquiv t) (Equiv.refl _))).trans
      (Equiv.sumArrowEquivProdArrow (Fin t) (Fin k) (Fin 2)).symm)
    (Equiv.refl _)).trans
      (Equiv.sumArrowEquivProdArrow (Fin t ⊕ Fin k) (Fin (m - (t + k))) (Fin 2)).symm).trans
      (Equiv.arrowCongr (wireIndex fit) (Equiv.refl _)))

private theorem pack_apply (z : (Slot k × BellHalf t) × Slot (m - (t + k)))
    (i : (Fin t ⊕ Fin k) ⊕ Fin (m - (t + k))) :
    pack fit z (wireIndex fit i) =
      Sum.elim (Sum.elim (tensorPowerEquiv t z.1.2) z.1.1) z.2 i := by
  change Sum.elim (Sum.elim (tensorPowerEquiv t z.1.2) z.1.1) z.2
    ((wireIndex fit).symm (wireIndex fit i)) = _
  rw [Equiv.symm_apply_apply]

end Wires

variable {a b : Type}

/-- Number of dead slots needed to fill the root register. -/
abbrev padSize (M : ℝ) (gates : List (Gate a b)) : ℕ :=
  rootSize M gates - (2 * teleReserve M + (stockList M gates).length)

/-- The local wire equivalence, with padding explicit in the domain. -/
def layoutEquiv (M : ℝ) (gates : List (Gate a b)) :
    (Slot (stockList M gates).length × BellHalf (2 * teleReserve M)) ×
      Slot (padSize M gates) ≃ Slot (rootSize M gates) :=
  pack (rootCfg M gates).hfit

private theorem loc_outside {m : ℕ} (c : SlotCfg m) (j : Fin m)
    (hj : ∀ i, c.pos i ≠ j) :
    c.loc j = if j.val < 2 * c.tele then bellAmp else deadAmp := by
  have hn : (List.finRange c.k).find? (fun i ↦ decide (c.pos i = j)) = none := by
    rw [List.find?_eq_none]
    intro i _
    simp [hj]
  simp [SlotCfg.loc, hn]

/-- Exact factorization of the root amplitude, including the phases of the weak pairs. -/
theorem rootCfg_amp (M : ℝ) (gates : List (Gate a b))
    (x y : (Slot (stockList M gates).length × BellHalf (2 * teleReserve M)) ×
      Slot (padSize M gates)) :
    (rootCfg M gates).pure.amp (layoutEquiv M gates x, layoutEquiv M gates y) =
      (ideal (stockList M gates)).amp (x.1.1, y.1.1) *
      (bellPureVector (2 * teleReserve M)).amp (x.1.2, y.1.2) *
      (zeroPad (padSize M gates)).amp x.2 * (zeroPad (padSize M gates)).amp y.2 := by
  let c := rootCfg M gates
  let fit : 2 * teleReserve M + (stockList M gates).length ≤ rootSize M gates := c.hfit
  have hb (i : Fin (2 * teleReserve M)) :
      c.loc (wireIndex fit (.inl (.inl i))) = bellAmp := by
    have hi : (wireIndex fit (.inl (.inl i))).val = i.val := rfl
    rw [loc_outside, hi, ite_eq_left (show i.val < 2 * c.tele from i.isLt)]
    intro q h
    have hge := c.hpos q
    rw [h, hi] at hge
    exact (not_le.mpr i.isLt) hge
  have hw (i : Fin (stockList M gates).length) :
      c.loc (wireIndex fit (.inl (.inr i))) =
        weakPairAmp ((1 / 2 : ℝ) ^ (stockList M gates).get i) :=
    c.loc_pos i
  have hd (i : Fin (padSize M gates)) :
      c.loc (wireIndex fit (.inr i)) = deadAmp := by
    have hi : (wireIndex fit (.inr i)).val = 2 * c.tele + c.k + i.val := rfl
    rw [loc_outside, hi, ite_eq_right (by omega)]
    intro q h
    have he : (c.pos q).val = 2 * c.tele + q.val := rfl
    have := congrArg Fin.val h
    rw [he, hi] at this
    omega
  change (∏ j, c.loc j (pack fit x j, pack fit y j)) = _
  rw [← Equiv.prod_comp (wireIndex fit), Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [pack_apply, Sum.elim_inl, Sum.elim_inr, hb, hw, hd]
  rw [ideal_amp, bell_prod, dead_prod]
  ring

section LocalMaps

variable {X D Y : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
  [Fintype Y] [DecidableEq Y]

def appendAndPack (e : X × D ≃ Y) (ρ : State D) : Channel X Y :=
  (Channel.reindex e).comp (fqswAppendStateRight ρ)

private theorem append_map (ρ : State D) (Z : CMatrix X) :
    (fqswAppendStateRight ρ).map Z = Z.kronecker ρ.matrix := by
  change ((Channel.idChannel X).prod (Channel.prepare (fun _ : PUnit.{1} ↦ ρ))).map
    ((Channel.reindex (fqswAppendRightUnitEquiv X)).map Z) = _
  have hu : (Channel.reindex (fqswAppendRightUnitEquiv X)).map Z =
      Z.kronecker (1 : CMatrix PUnit.{1}) := by
    ext i j
    rw [reindex_map_apply]
    simp [fqswAppendRightUnitEquiv, Matrix.kronecker, Matrix.kroneckerMap_apply]
  have hid : (Channel.idChannel X).map Z = Z := by
    ext i j
    simp [Channel.idChannel, MatrixMap.ofKraus]
  have hp : (Channel.prepare (fun _ : PUnit.{1} ↦ ρ)).map (1 : CMatrix PUnit.{1}) =
      ρ.matrix := by rw [Channel.prepare_map]; simp
  rw [hu, Channel.prod_map_kronecker, hid, hp]

private theorem pack_map (e : X × D ≃ Y) (ρ : State D) (Z : CMatrix X) (i j : X × D) :
    (appendAndPack e ρ).map Z (e i) (e j) = Z i.1 j.1 * ρ.matrix i.2 j.2 := by
  change (Channel.reindex e).map ((fqswAppendStateRight ρ).map Z) _ _ = _
  rw [reindex_map_apply, e.symm_apply_apply, e.symm_apply_apply, append_map]
  rfl

theorem both_pack_map (e : X × D ≃ Y) (ρ : State D) (Z : CMatrix (X × X))
    (i j k l : X × D) :
    ((appendAndPack e ρ).prod (appendAndPack e ρ)).map Z (e i, e j) (e k, e l) =
      Z (i.1, j.1) (k.1, l.1) * ρ.matrix i.2 k.2 * ρ.matrix j.2 l.2 := by
  let Φ := appendAndPack e ρ
  change (∑ v, ∑ v', ∑ u, ∑ u', Z (u, v) (u', v') *
    Φ.map (Matrix.single u u' 1) (e i) (e k) * Φ.map (Matrix.single v v' 1) (e j) (e l)) = _
  simp only [Φ, pack_map, Matrix.single_apply, ite_and, ite_mul, mul_ite, one_mul,
    zero_mul, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

end LocalMaps

/-- Locally pad and arrange each party's weak slots and teleportation halves. -/
def layoutChannel (M : ℝ) (gates : List (Gate a b)) :
    Channel (Slot (stockList M gates).length × BellHalf (2 * teleReserve M))
      (Slot (rootSize M gates)) :=
  appendAndPack (layoutEquiv M gates) (zeroPad (padSize M gates)).state

/-- The physical Bell reserve and the ideal weak stock give precisely the root
state after the two local zero-padding and layout channels. -/
theorem rootCfg_layout (M : ℝ) (gates : List (Gate a b)) :
    ((layoutChannel M gates).prod (layoutChannel M gates)).applyState
      ((appendBellResource (2 * teleReserve M)).applyState (ideal (stockList M gates)).state) =
      (rootCfg M gates).pure.state := by
  apply State.ext
  ext ⟨x, y⟩ ⟨u, v⟩
  obtain ⟨i, rfl⟩ := (layoutEquiv M gates).surjective x
  obtain ⟨j, rfl⟩ := (layoutEquiv M gates).surjective y
  obtain ⟨k, rfl⟩ := (layoutEquiv M gates).surjective u
  obtain ⟨l, rfl⟩ := (layoutEquiv M gates).surjective v
  simp only [Channel.applyState, layoutChannel, both_pack_map, appendBellResource_apply,
    bellResource_eq_bellPureVector, PureVector.state_matrix_apply, rootCfg_amp, star_mul]
  ring

/-- Replacing the weak register by an approximation costs at most its original
full trace norm error, with the high-angle reserve and padding included. -/
theorem layout_error_le (M : ℝ) (gates : List (Gate a b))
    (ψ : State (Slot (stockList M gates).length × Slot (stockList M gates).length)) :
    traceNorm ((((layoutChannel M gates).prod (layoutChannel M gates)).applyState
      ((appendBellResource (2 * teleReserve M)).applyState ψ)).matrix -
      (rootCfg M gates).pure.state.matrix) ≤
    traceNorm (ψ.matrix - (ideal (stockList M gates)).state.matrix) := by
  rw [← rootCfg_layout M gates]
  let Φ := ((layoutChannel M gates).prod (layoutChannel M gates)).comp
    (appendBellResource (2 * teleReserve M))
  have h := Channel.normalizedTraceDistance_applyState_le Φ ψ (ideal (stockList M gates)).state
  unfold State.normalizedTraceDistance QIT.normalizedTraceDistance QIT.traceNormDistance at h
  exact (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 1 / 2)).mp h

end
end Decoupling.LOCC.WeakStock
