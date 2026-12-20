import Decoupling.LOCC.HighAngleBranch
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Slot model, group arithmetic and sign-correction constants

This module provides the slot-level resource model for the adaptive
sign-correction construction (issues #39–#41, hSim task T1):

* the slot register `Slot m = Fin m → Fin 2`, the Bell and dead-slot amplitudes
  `bellAmp` and `deadAmp`, and the normalized configuration state `SlotCfg.pure`;
* consumption, angle replacement and teleportation on a slot configuration, with
  exact local-amplitude, alive-count and product-amplitude recursions;
* the addressing equivalences `slotSplit`, `slotSplitTwo` and `shiftTwo`, and the
  cross-laboratory Bell-pair identity `bellResource_two_eq`;
* the group arithmetic `groupOf`, including `groupOf_spec` for `0 < |θ| ≤ 1`,
  doubling and request-probability estimates;
* the constants `C1'`, `C2`, `C3`, `m0`, deterministic reservations and stock
  counts, and `SlotCfg.findGroup` with its specification lemmas.

`SlotCfg.withAngle_alive_sub` is the general exact angle-update identity. The
unchanged-count corollary `SlotCfg.withAngle_alive` additionally requires the old
angle not to belong to the group being counted. In `bellResource_two_eq`, the
amplitudes pair Alice's and Bob's corresponding wires, matching `amp_teleport`
and the physical two-Bell resource.

The adaptive loop, overflow bookkeeping and Rényi truncation are not declared in
this module.
-/

open scoped BigOperators ComplexOrder MatrixOrder Matrix

open QIT

namespace Decoupling.LOCC

noncomputable section

/-! ## Constants -/

/-- Reservation constant: `N_h = ⌈C1' · M · 2^h⌉₊`, teleportation reserve `⌈C1' · M⌉₊`. -/
def C1' : ℝ := 400

/-- Rényi constant: `log₂ Σ_s λ_s^{3/4} ≤ C2 · M`. -/
def C2 : ℝ := 1700

/-- Truncation threshold constant `C3 = C2 + 800`. -/
def C3 : ℝ := 2500

/-- The threshold below which the adaptive construction is replaced by the
identity protocol. -/
def m0 : ℝ := 1 / 32

/-- The number of weak pairs of angle `2^{-h}` reserved for `M`. -/
def reserve (M : ℝ) (h : ℕ) : ℕ := ⌈C1' * M * (2 : ℝ) ^ h⌉₊

/-- The number of two-Bell-pair units reserved for teleportation. -/
def teleReserve (M : ℝ) : ℕ := ⌈C1' * M⌉₊

/-! ## Casts for `consume` -/

/-- `k - 1 + 1 = k` for a nonempty index type. -/
private theorem pred_succ {k : ℕ} (q : Fin k) : k - 1 + 1 = k :=
  Nat.sub_add_cancel (Nat.one_le_of_lt q.isLt)

/-- `q.succAbove` for `q : Fin k`: the `i`-th index of `Fin k` other than `q`. -/
private def succAboveOf {k : ℕ} (q : Fin k) (i : Fin (k - 1)) : Fin k :=
  Fin.cast (pred_succ q) ((Fin.cast (pred_succ q).symm q).succAbove i)

private theorem succAboveOf_injective {k : ℕ} (q : Fin k) : Function.Injective (succAboveOf q) := by
  intro i j h
  have h' : (Fin.cast (pred_succ q).symm q).succAbove i = (Fin.cast (pred_succ q).symm q).succAbove j :=
    Fin.cast_injective (pred_succ q) h
  exact Fin.succAbove_right_injective h'

/-- `Fin.succAboveEmb q` for `q : Fin k`. -/
private def succAboveEmbOf {k : ℕ} (q : Fin k) : Fin (k - 1) ↪ Fin k :=
  ⟨succAboveOf q, succAboveOf_injective q⟩

@[simp] private theorem succAboveEmbOf_apply {k : ℕ} (q : Fin k) (i : Fin (k - 1)) :
    succAboveEmbOf q i = succAboveOf q i := rfl

private theorem succAboveOf_ne {k : ℕ} (q : Fin k) (i : Fin (k - 1)) : succAboveOf q i ≠ q := by
  intro h
  have hval := congrArg (fun x : Fin k => x.val) h
  simp only [succAboveOf, Fin.val_cast] at hval
  rw [← Fin.val_cast (pred_succ q).symm q] at hval
  exact Fin.succAbove_ne _ _ (Fin.val_injective hval)

private theorem succAboveOf_surj {k : ℕ} (q : Fin k) {x : Fin k} (hx : x ≠ q) :
    ∃ i, succAboveOf q i = x := by
  have hx' : Fin.cast (pred_succ q).symm x ≠ Fin.cast (pred_succ q).symm q :=
    fun h => hx (Fin.cast_injective _ h)
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hx'
  refine ⟨i, Fin.ext ?_⟩
  rw [← Fin.val_cast (pred_succ q).symm x, ← hi]
  rfl

/-- The card of a filtered set, before and after removing the index `q`. -/
private theorem card_filter_succAboveOf {k : ℕ} (q : Fin k) (p : Fin k → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun i : Fin (k - 1) => p (succAboveOf q i))).card
      = (Finset.univ.filter p).card - (if p q then 1 else 0) := by
  have hmap : Finset.map (succAboveEmbOf q) (Finset.univ.filter (fun i : Fin (k - 1) => p (succAboveOf q i)))
      = (Finset.univ.filter p).erase q := by
    apply Finset.ext
    intro x
    simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
      succAboveEmbOf_apply]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨succAboveOf_ne q i, hi⟩
    · rintro ⟨hne, hp⟩
      obtain ⟨i, rfl⟩ := succAboveOf_surj q hne
      exact ⟨i, hp, rfl⟩
  rw [← Finset.card_map (succAboveEmbOf q), hmap, Finset.card_erase_eq_ite]
  by_cases hpq : p q
  · simp [hpq]
  · simp [hpq]

/-! ## The slot register and its amplitudes -/

/-- The qubit-slot register: slot `j` holds one qubit at Alice and one at Bob. -/
abbrev Slot (m : ℕ) : Type := Fin m → Fin 2

/-- The amplitude of one alive Bell pair on a slot, `(|00⟩ + |11⟩)/√2`
(**D5**: uncurried, like `weakPairAmp`). -/
def bellAmp : Fin 2 × Fin 2 → ℂ :=
  fun z => if z = (0, 0) then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    else if z = (1, 1) then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0

/-- The amplitude of one dead (reset) slot, `|00⟩` (**D5**: uncurried). -/
def deadAmp : Fin 2 × Fin 2 → ℂ :=
  fun z => if z = (0, 0) then 1 else 0

@[simp] theorem bellAmp_00 : bellAmp (0, 0) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by simp [bellAmp]

@[simp] theorem bellAmp_11 : bellAmp (1, 1) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by simp [bellAmp]

@[simp] theorem bellAmp_01 : bellAmp (0, 1) = 0 := by simp [bellAmp]

@[simp] theorem bellAmp_10 : bellAmp (1, 0) = 0 := by simp [bellAmp]

@[simp] theorem deadAmp_00 : deadAmp (0, 0) = 1 := by simp [deadAmp]

/-- The amplitude of the maximally entangled pair, in `bellAmp` form. -/
theorem bellAmp_eq (u v : Fin 2) :
    bellAmp (u, v) = if u = v then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0 := by
  fin_cases u <;> fin_cases v <;> simp

/-- **Indexed by the register size** (I5): no size field, hence no casts in
any statement. -/
structure SlotCfg (m : ℕ) where
  tele : ℕ
  k : ℕ
  ang : Fin k → ℝ
  pos : Fin k ↪ Fin m
  hpos : ∀ i, 2 * tele ≤ (pos i).val
  hfit : 2 * tele + k ≤ m

/-- The local amplitude of slot `j`: the weak pair at `pos i` if `j = pos i`,
a Bell pair in the teleportation reserve, otherwise dead (D5: uncurried). -/
def SlotCfg.loc {m : ℕ} (c : SlotCfg m) (j : Fin m) : Fin 2 × Fin 2 → ℂ :=
  match (List.finRange c.k).find? (fun i : Fin c.k => decide (c.pos i = j)) with
  | some i => weakPairAmp (c.ang i)
  | none => if j.val < 2 * c.tele then bellAmp else deadAmp

/-- The amplitude of the ideal stock `slotPure cfg`, slot-wise product. -/
def SlotCfg.amp {m : ℕ} (c : SlotCfg m) : Slot m × Slot m → ℂ :=
  fun ss => ∏ j : Fin m, c.loc j (ss.1 j, ss.2 j)

/-! ## The `loc` lemmas -/

private theorem SlotCfg.loc_some {m : ℕ} (c : SlotCfg m) {j : Fin m} {i : Fin c.k}
    (h : (List.finRange c.k).find? (fun i : Fin c.k => decide (c.pos i = j)) = some i) :
    c.loc j = weakPairAmp (c.ang i) := by
  unfold SlotCfg.loc
  rw [h]

private theorem SlotCfg.loc_none {m : ℕ} (c : SlotCfg m) {j : Fin m}
    (h : (List.finRange c.k).find? (fun i : Fin c.k => decide (c.pos i = j)) = none) :
    c.loc j = if j.val < 2 * c.tele then bellAmp else deadAmp := by
  unfold SlotCfg.loc
  rw [h]

theorem SlotCfg.loc_pos {m : ℕ} (c : SlotCfg m) (q : Fin c.k) :
    c.loc (c.pos q) = weakPairAmp (c.ang q) := by
  unfold SlotCfg.loc
  split
  · rename_i i hi
    have hp : c.pos i = c.pos q := by simpa using List.find?_some hi
    rw [← c.pos.injective hp]
  · rename_i hn
    exact absurd (List.find?_eq_none.1 hn q (List.mem_finRange q)) (by simp)

/-! ## Normalisation -/

private theorem weakPairAmp_normSq_sum (x : ℝ) :
    ∑ z : Fin 2 × Fin 2, Complex.normSq (weakPairAmp x z) = 1 := by
  have h := (weakPair x).trace_rankOne_eq_one
  rw [rankOneMatrix_trace] at h
  change (∑ z : Fin 2 × Fin 2, weakPairAmp x z * star (weakPairAmp x z)) = 1 at h
  have h2 : ((∑ z : Fin 2 × Fin 2, Complex.normSq (weakPairAmp x z) : ℝ) : ℂ)
      = ((1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum _ _]
    refine Eq.trans (Finset.sum_congr rfl fun z _ => ?_) h
    rw [Complex.normSq_eq_conj_mul_self]
    exact mul_comm _ _
  exact_mod_cast h2

private theorem bellAmp_normSq_sum : ∑ z : Fin 2 × Fin 2, Complex.normSq (bellAmp z) = 1 := by
  simp [bellAmp, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.normSq_eq_norm_sq]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

private theorem deadAmp_normSq_sum : ∑ z : Fin 2 × Fin 2, Complex.normSq (deadAmp z) = 1 := by
  simp [deadAmp]

/-- Every slot amplitude is normalized. -/
private theorem SlotCfg.loc_normSq_sum {m : ℕ} (c : SlotCfg m) (j : Fin m) :
    ∑ z : Fin 2 × Fin 2, Complex.normSq (c.loc j z) = 1 := by
  cases hf : (List.finRange c.k).find? (fun i : Fin c.k => decide (c.pos i = j)) with
  | some i =>
      rw [SlotCfg.loc_some c hf]
      exact weakPairAmp_normSq_sum _
  | none =>
      rw [SlotCfg.loc_none c hf]
      by_cases hj : j.val < 2 * c.tele
      · rw [ite_eq_left hj]
        exact bellAmp_normSq_sum
      · rw [ite_eq_right hj]
        exact deadAmp_normSq_sum

/-- Alice's slots and Bob's slots, as one function into pairs. -/
private def slotProdEquiv (m : ℕ) : Slot m × Slot m ≃ (Fin m → Fin 2 × Fin 2) where
  toFun ss j := (ss.1 j, ss.2 j)
  invFun z := (fun j => (z j).1, fun j => (z j).2)
  left_inv := by
    rintro ⟨s, s'⟩
    rfl
  right_inv := by
    intro z
    funext j
    rfl

/-- `∑ ‖amp‖² = 1` for the slot-wise product (the normalisation of `SlotCfg.pure`). -/
private theorem SlotCfg.normSq_sum {m : ℕ} (c : SlotCfg m) : ∑ ss, Complex.normSq (c.amp ss) = 1 := by
  have key : ∀ ss : Slot m × Slot m,
      Complex.normSq (c.amp ss) = ∏ j : Fin m, Complex.normSq (c.loc j (ss.1 j, ss.2 j)) := by
    intro ss
    rw [SlotCfg.amp, map_prod]
  rw [Fintype.sum_equiv (slotProdEquiv m) (fun ss => Complex.normSq (c.amp ss))
    (fun z : Fin m → Fin 2 × Fin 2 => ∏ j, Complex.normSq (c.loc j (z j)))
    (fun ss => by rw [key]; rfl)]
  calc (∑ x : Fin m → Fin 2 × Fin 2, ∏ j, Complex.normSq (c.loc j (x j)))
      = ∏ j : Fin m, ∑ z : Fin 2 × Fin 2, Complex.normSq (c.loc j z) :=
        (Fintype.prod_sum (fun (j : Fin m) (z : Fin 2 × Fin 2) => Complex.normSq (c.loc j z))).symm
    _ = ∏ j : Fin m, 1 := Finset.prod_congr rfl fun j _ => c.loc_normSq_sum j
    _ = 1 := by simp

/-- The squared norm of the stock amplitude sums to one (acceptance item 1:
`Fintype.prod_sum` and multiplicativity of `Complex.normSq`). -/
theorem SlotCfg.amp_normSq_sum {m : ℕ} (c : SlotCfg m) : ∑ ss, Complex.normSq (c.amp ss) = 1 :=
  SlotCfg.normSq_sum c

/-- `slotPure cfg`: the pure state of amplitude `c.amp`. -/
def SlotCfg.pure {m : ℕ} (c : SlotCfg m) : PureVector (Slot m × Slot m) where
  amp := c.amp
  trace_rankOne_eq_one := by
    rw [rankOneMatrix_trace]
    change (∑ ss : Slot m × Slot m, c.amp ss * star (c.amp ss)) = 1
    have h : ∀ ss : Slot m × Slot m,
        c.amp ss * star (c.amp ss) = ((Complex.normSq (c.amp ss) : ℝ) : ℂ) := by
      intro ss
      rw [Complex.normSq_eq_conj_mul_self]
      exact mul_comm _ _
    simp only [h]
    rw [← Complex.ofReal_one, ← Complex.ofReal_sum]
    exact congrArg Complex.ofReal (SlotCfg.normSq_sum c)

/-- The pair `q` has been consumed: `tele` and `m` unchanged, `k - 1` pairs,
angles and positions re-indexed by `q.succAbove`.  The casts are those of the
controller's note: `q : Fin c.k` is not of the form `Fin (n + 1)`. -/
def SlotCfg.consume {m : ℕ} (c : SlotCfg m) (q : Fin c.k) : SlotCfg m where
  tele := c.tele
  k := c.k - 1
  ang := fun i => c.ang (succAboveOf q i)
  pos := (succAboveEmbOf q).trans c.pos
  hpos := by
    intro i
    exact c.hpos (succAboveOf q i)
  hfit := by have := c.hfit; omega

/-- The angle of pair `q` replaced by `θ`. -/
def SlotCfg.withAngle {m : ℕ} (c : SlotCfg m) (q : Fin c.k) (θ : ℝ) : SlotCfg m where
  tele := c.tele
  k := c.k
  ang := Function.update c.ang q θ
  pos := c.pos
  hpos := c.hpos
  hfit := c.hfit

/-- The two leading Bell slots are consumed; the index drops from `m' + 2` to `m'`. -/
def SlotCfg.teleport {m' t : ℕ} (c : SlotCfg (m' + 2)) (ht : c.tele = t + 1) : SlotCfg m' where
  tele := t
  k := c.k
  ang := c.ang
  pos := ⟨fun i => ⟨(c.pos i).val - 2, by
      have h1 := (c.pos i).isLt
      have h2 := c.hpos i
      omega⟩, fun i j h => by
    have h' : (c.pos i).val - 2 = (c.pos j).val - 2 := congrArg (fun x : Fin m' => x.val) h
    have h1 := c.hpos i
    have h2 := c.hpos j
    exact c.pos.injective (Fin.val_injective (by omega))⟩
  hpos := by
    intro i
    have h2 := c.hpos i
    show 2 * t ≤ (c.pos i).val - 2
    omega
  hfit := by
    have h := c.hfit
    omega

/-- The number of alive pairs of group `h`, i.e. of angle `2^{-h}`. -/
def SlotCfg.alive {m : ℕ} (c : SlotCfg m) (h : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin c.k => c.ang i = (1 / 2 : ℝ) ^ h)).card

/-- The consumed configuration, slot by slot. -/
private theorem SlotCfg.loc_consume {m : ℕ} (c : SlotCfg m) (q : Fin c.k) (j : Fin m) :
    (c.consume q).loc j = if j = c.pos q then deadAmp else c.loc j := by
  by_cases hj : j = c.pos q
  · subst hj
    have hnone : (List.finRange (c.k - 1)).find? (fun i : Fin (c.k - 1) =>
        decide (c.pos (succAboveOf q i) = c.pos q)) = none := by
      rw [List.find?_eq_none]
      intro i _
      simp only [decide_eq_true_eq]
      intro h
      exact succAboveOf_ne q i (c.pos.injective h)
    have hnone' : (List.finRange (c.consume q).k).find? (fun i : Fin (c.consume q).k =>
        decide ((c.consume q).pos i = c.pos q)) = none := hnone
    rw [SlotCfg.loc_none (c.consume q) hnone', ite_eq_left rfl]
    have hp := c.hpos q
    show (if (c.pos q).val < 2 * c.tele then bellAmp else deadAmp) = deadAmp
    rw [ite_eq_right (by omega)]
  · rw [ite_eq_right hj]
    cases hf : (List.finRange c.k).find? (fun i : Fin c.k => decide (c.pos i = j)) with
    | none =>
      have hnone : (List.finRange (c.k - 1)).find? (fun i : Fin (c.k - 1) =>
          decide (c.pos (succAboveOf q i) = j)) = none := by
        rw [List.find?_eq_none]
        intro i _
        simp only [decide_eq_true_eq]
        intro h
        exact List.find?_eq_none.1 hf _ (List.mem_finRange _) (by simpa using h)
      have hnone' : (List.finRange (c.consume q).k).find? (fun i : Fin (c.consume q).k =>
          decide ((c.consume q).pos i = j)) = none := hnone
      rw [SlotCfg.loc_none (c.consume q) hnone', SlotCfg.loc_none c hf]
      rfl
    | some i =>
      have hpi : c.pos i = j := by simpa using List.find?_some hf
      have hiq : i ≠ q := fun h => hj (by rw [← hpi, h])
      obtain ⟨i₀, hi₀⟩ := succAboveOf_surj q hiq
      cases hfc : (List.finRange (c.k - 1)).find? (fun i' : Fin (c.k - 1) =>
          decide (c.pos (succAboveOf q i') = j)) with
      | none =>
        exfalso
        refine List.find?_eq_none.1 hfc i₀ (List.mem_finRange i₀) ?_
        simp only [decide_eq_true_eq]
        rw [hi₀]
        exact hpi
      | some i₁ =>
        have hp1 : c.pos (succAboveOf q i₁) = j := by simpa using List.find?_some hfc
        have hi1 : i₁ = i₀ :=
          succAboveOf_injective q ((c.pos.injective (hp1.trans hpi.symm)).trans hi₀.symm)
        have hfc' : (List.finRange (c.consume q).k).find? (fun i' : Fin (c.consume q).k =>
            decide ((c.consume q).pos i' = j)) = some i₁ := hfc
        rw [SlotCfg.loc_some (c.consume q) hfc', SlotCfg.loc_some c hf]
        show weakPairAmp (c.ang (succAboveOf q i₁)) = weakPairAmp (c.ang i)
        rw [hi1, hi₀]

theorem SlotCfg.loc_consume_of_ne {m : ℕ} (c : SlotCfg m) (q : Fin c.k) (j : Fin m) (hj : j ≠ c.pos q) :
    (c.consume q).loc j = c.loc j := by
  rw [SlotCfg.loc_consume c q j, ite_eq_right hj]

theorem SlotCfg.loc_consume_pos {m : ℕ} (c : SlotCfg m) (q : Fin c.k) :
    (c.consume q).loc (c.pos q) = deadAmp := by
  rw [SlotCfg.loc_consume c q (c.pos q), ite_eq_left rfl]

/-- The re-angled configuration, slot by slot. -/
private theorem SlotCfg.loc_withAngle {m : ℕ} (c : SlotCfg m) (q : Fin c.k) (θ : ℝ) (j : Fin m) :
    (c.withAngle q θ).loc j = if j = c.pos q then weakPairAmp θ else c.loc j := by
  by_cases hj : j = c.pos q
  · subst hj
    rw [ite_eq_left rfl]
    have h := SlotCfg.loc_pos (c.withAngle q θ) q
    have hang : (c.withAngle q θ).ang q = θ := by
      simp only [SlotCfg.withAngle]
      exact Function.update_self q θ c.ang
    rw [show (c.withAngle q θ).pos q = c.pos q from rfl, hang] at h
    exact h
  · rw [ite_eq_right hj]
    cases hf : (List.finRange c.k).find? (fun i : Fin c.k => decide (c.pos i = j)) with
    | none =>
      have hn' : (List.finRange (c.withAngle q θ).k).find? (fun i : Fin (c.withAngle q θ).k =>
          decide ((c.withAngle q θ).pos i = j)) = none := hf
      rw [SlotCfg.loc_none (c.withAngle q θ) hn', SlotCfg.loc_none c hf]
      rfl
    | some i =>
      have hs' : (List.finRange (c.withAngle q θ).k).find? (fun i : Fin (c.withAngle q θ).k =>
          decide ((c.withAngle q θ).pos i = j)) = some i := hf
      have hpi : c.pos i = j := by simpa using List.find?_some hf
      have hiq : i ≠ q := fun h => hj (by rw [← hpi, h])
      rw [SlotCfg.loc_some (c.withAngle q θ) hs', SlotCfg.loc_some c hf]
      show weakPairAmp (Function.update c.ang q θ i) = weakPairAmp (c.ang i)
      rw [Function.update_of_ne hiq]

/-! ## The `alive` lemmas -/

theorem SlotCfg.consume_alive {m : ℕ} (c : SlotCfg m) (q : Fin c.k) (h : ℕ) :
    (c.consume q).alive h = c.alive h - (if c.ang q = (1 / 2 : ℝ) ^ h then 1 else 0) :=
  card_filter_succAboveOf q (fun i => c.ang i = (1 / 2 : ℝ) ^ h)

/-- The exact change of the alive count under `withAngle`. -/
theorem SlotCfg.withAngle_alive_sub {m : ℕ} (c : SlotCfg m) (q : Fin c.k) (θ : ℝ) (h : ℕ)
    (hθ : θ ≠ (1 / 2 : ℝ) ^ h) :
    (c.withAngle q θ).alive h = c.alive h - (if c.ang q = (1 / 2 : ℝ) ^ h then 1 else 0) := by
  have hmap : (Finset.univ.filter (fun i : Fin c.k => Function.update c.ang q θ i = (1 / 2 : ℝ) ^ h))
      = (Finset.univ.filter (fun i : Fin c.k => c.ang i = (1 / 2 : ℝ) ^ h)).erase q := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hi : i = q
    · subst hi
      rw [Function.update_self]
      constructor
      · intro hh
        exact absurd hh hθ
      · intro hh
        exact absurd rfl hh.1
    · rw [Function.update_of_ne hi]
      exact ⟨fun hh => ⟨hi, hh⟩, fun hh => hh.2⟩
  show (Finset.univ.filter (fun i : Fin c.k => Function.update c.ang q θ i = (1 / 2 : ℝ) ^ h)).card
      = (Finset.univ.filter (fun i : Fin c.k => c.ang i = (1 / 2 : ℝ) ^ h)).card
        - (if c.ang q = (1 / 2 : ℝ) ^ h then 1 else 0)
  rw [hmap, Finset.card_erase_eq_ite]
  by_cases hq : c.ang q = (1 / 2 : ℝ) ^ h
  · have hm : q ∈ Finset.univ.filter (fun i : Fin c.k => c.ang i = (1 / 2 : ℝ) ^ h) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hq]
    rw [ite_eq_left hm, ite_eq_left hq]
  · have hm : q ∉ Finset.univ.filter (fun i : Fin c.k => c.ang i = (1 / 2 : ℝ) ^ h) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hq, not_false_iff]
    rw [ite_eq_right hm, ite_eq_right hq, Nat.sub_zero]

/-- The alive count is unchanged when neither the old nor the new angle of `q`
is of group `h` (the printed statement lacked the hypothesis on `c.ang q`). -/
theorem SlotCfg.withAngle_alive {m : ℕ} (c : SlotCfg m) (q : Fin c.k) (θ : ℝ) (h : ℕ)
    (hθ : θ ≠ (1 / 2 : ℝ) ^ h) (hq : c.ang q ≠ (1 / 2 : ℝ) ^ h) :
    (c.withAngle q θ).alive h = c.alive h := by
  rw [SlotCfg.withAngle_alive_sub c q θ h hθ, ite_eq_right hq, Nat.sub_zero]

theorem SlotCfg.teleport_alive {m' t : ℕ} (c : SlotCfg (m' + 2)) (ht : c.tele = t + 1) (h : ℕ) :
    (c.teleport ht).alive h = c.alive h := rfl

/-! ## Addressing equivalences -/

/-- Splitting off the slot `p`; `Fin.insertNthEquiv` needs `.symm` (I5). -/
def slotSplit (m' : ℕ) (p : Fin (m' + 1)) : Slot (m' + 1) ≃ Fin 2 × Slot m' :=
  (Fin.insertNthEquiv (fun _ : Fin (m' + 1) => Fin 2) p).symm

/-- Splitting off the two leading slots 0 and 1 (M7, D14: the second split is at
`0` of the remaining register, and the associativity equivalence is reversed). -/
def slotSplitTwo (m' : ℕ) : Slot (m' + 2) ≃ (Fin 2 × Fin 2) × Slot m' :=
  (slotSplit (m' + 1) 0).trans
    ((Equiv.prodCongr (Equiv.refl (Fin 2)) (slotSplit m' 0)).trans
      (Equiv.prodAssoc (Fin 2) (Fin 2) (Slot m')).symm)

/-- The `i`-th remaining slot after the two leading slots. -/
def shiftTwo (m' : ℕ) (i : Fin m') : Fin (m' + 2) := ⟨i.val + 2, by omega⟩

@[simp] theorem shiftTwo_val (m' : ℕ) (i : Fin m') : (shiftTwo m' i).val = i.val + 2 := rfl

@[simp] theorem shiftTwo_ne_zero (m' : ℕ) (i : Fin m') : shiftTwo m' i ≠ 0 := by
  intro h
  have hv := congrArg (fun x : Fin (m' + 2) => x.val) h
  simp at hv

@[simp] theorem shiftTwo_ne_one (m' : ℕ) (i : Fin m') : shiftTwo m' i ≠ 1 := by
  intro h
  have hv := congrArg (fun x : Fin (m' + 2) => x.val) h
  simp at hv

private theorem shiftTwo_injective (m' : ℕ) : Function.Injective (shiftTwo m') := by
  intro i j h
  apply Fin.val_injective
  have hv := congrArg (fun x : Fin (m' + 2) => x.val) h
  simp only [shiftTwo_val] at hv
  omega

/-! ## The split lemmas -/

/-- Splitting a product over a set of slots at the slot `p`. -/
private theorem prod_erase_split {m : ℕ} (t : Finset (Fin m)) (g : Fin m → ℂ) (p : Fin m)
    (hp : p ∈ t) : ∏ j ∈ t, g j = g p * ∏ j ∈ t.erase p, g j :=
  (Finset.mul_prod_erase t g hp).symm

theorem SlotCfg.amp_split {m' : ℕ} (c : SlotCfg (m' + 1)) (q : Fin c.k) (s s' : Slot (m' + 1)) :
    c.amp (s, s') = weakPairAmp (c.ang q) (s (c.pos q), s' (c.pos q)) *
      (c.consume q).amp (Function.update s (c.pos q) 0, Function.update s' (c.pos q) 0) := by
  have h1 : c.amp (s, s') = c.loc (c.pos q) (s (c.pos q), s' (c.pos q)) *
      ∏ j ∈ Finset.univ.erase (c.pos q), c.loc j (s j, s' j) :=
    prod_erase_split Finset.univ _ _ (Finset.mem_univ _)
  have h2 : (c.consume q).amp (Function.update s (c.pos q) 0, Function.update s' (c.pos q) 0)
      = (c.consume q).loc (c.pos q)
          (Function.update s (c.pos q) 0 (c.pos q), Function.update s' (c.pos q) 0 (c.pos q)) *
      ∏ j ∈ Finset.univ.erase (c.pos q), (c.consume q).loc j
        (Function.update s (c.pos q) 0 j, Function.update s' (c.pos q) 0 j) :=
    prod_erase_split Finset.univ _ _ (Finset.mem_univ _)
  rw [h1, h2, SlotCfg.loc_pos, SlotCfg.loc_consume_pos, Function.update_self, Function.update_self,
    deadAmp_00, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have hne : j ≠ c.pos q := fun h => (Finset.mem_erase.1 hj).1 h
  rw [SlotCfg.loc_consume c q j, ite_eq_right hne, Function.update_of_ne hne,
    Function.update_of_ne hne]

theorem SlotCfg.amp_split_withAngle {m' : ℕ} (c : SlotCfg (m' + 1)) (q : Fin c.k) (θ : ℝ)
    (s s' : Slot (m' + 1)) :
    (c.withAngle q θ).amp (s, s') = weakPairAmp θ (s (c.pos q), s' (c.pos q)) *
      (c.consume q).amp (Function.update s (c.pos q) 0, Function.update s' (c.pos q) 0) := by
  have h1 : (c.withAngle q θ).amp (s, s') = (c.withAngle q θ).loc (c.pos q) (s (c.pos q), s' (c.pos q)) *
      ∏ j ∈ Finset.univ.erase (c.pos q), (c.withAngle q θ).loc j (s j, s' j) :=
    prod_erase_split Finset.univ _ _ (Finset.mem_univ _)
  have h2 : (c.consume q).amp (Function.update s (c.pos q) 0, Function.update s' (c.pos q) 0)
      = (c.consume q).loc (c.pos q)
          (Function.update s (c.pos q) 0 (c.pos q), Function.update s' (c.pos q) 0 (c.pos q)) *
      ∏ j ∈ Finset.univ.erase (c.pos q), (c.consume q).loc j
        (Function.update s (c.pos q) 0 j, Function.update s' (c.pos q) 0 j) :=
    prod_erase_split Finset.univ _ _ (Finset.mem_univ _)
  rw [h1, h2, SlotCfg.loc_withAngle c q θ (c.pos q), ite_eq_left rfl, SlotCfg.loc_consume_pos,
    Function.update_self, Function.update_self, deadAmp_00, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have hne : j ≠ c.pos q := fun h => (Finset.mem_erase.1 hj).1 h
  rw [SlotCfg.loc_consume c q j, ite_eq_right hne, Function.update_of_ne hne,
    Function.update_of_ne hne, SlotCfg.loc_withAngle c q θ j, ite_eq_right hne]

/-- The position embedding after teleportation, slot by slot. -/
private theorem SlotCfg.teleport_pos_iff {m' t : ℕ} (c : SlotCfg (m' + 2)) (ht : c.tele = t + 1)
    (i' : Fin c.k) (i : Fin m') :
    (c.teleport ht).pos i' = i ↔ c.pos i' = shiftTwo m' i := by
  have hv : ((c.teleport ht).pos i').val = (c.pos i').val - 2 := rfl
  have hsv : (shiftTwo m' i).val = i.val + 2 := rfl
  have hge : 2 ≤ (c.pos i').val := by
    have := c.hpos i'
    rw [ht] at this
    omega
  constructor
  · intro h
    have h1 : ((c.teleport ht).pos i').val = i.val := by rw [h]
    rw [hv] at h1
    apply Fin.val_injective
    show (c.pos i').val = i.val + 2
    omega
  · intro h
    have h1 : (c.pos i').val = (shiftTwo m' i).val := by rw [← h]
    rw [hsv] at h1
    apply Fin.val_injective
    show (c.pos i').val - 2 = i.val
    omega

theorem SlotCfg.amp_teleport {m' t : ℕ} (c : SlotCfg (m' + 2)) (ht : c.tele = t + 1)
    (s s' : Slot (m' + 2)) :
    c.amp (s, s') = bellAmp (s 0, s' 0) * bellAmp (s 1, s' 1) *
      (c.teleport ht).amp (fun i => s (shiftTwo m' i), fun i => s' (shiftTwo m' i)) := by
  have hge : ∀ i : Fin c.k, 2 * (t + 1) ≤ (c.pos i).val := by
    intro i
    rw [← ht]
    exact c.hpos i
  have hloc0 : c.loc 0 = bellAmp := by
    have hn : (List.finRange c.k).find? (fun i : Fin c.k => decide (c.pos i = 0)) = none := by
      rw [List.find?_eq_none]
      intro i _
      simp only [decide_eq_true_eq]
      intro h
      have hv := Fin.val_eq_of_eq h
      simp only [Fin.val_zero] at hv
      have := hge i
      omega
    rw [SlotCfg.loc_none c hn, ht, ite_eq_left (by simp only [Fin.val_zero]; omega)]
  have hloc1 : c.loc 1 = bellAmp := by
    have hn : (List.finRange c.k).find? (fun i : Fin c.k => decide (c.pos i = 1)) = none := by
      rw [List.find?_eq_none]
      intro i _
      simp only [decide_eq_true_eq]
      intro h
      have hv := Fin.val_eq_of_eq h
      simp only [Fin.val_one] at hv
      have := hge i
      omega
    rw [SlotCfg.loc_none c hn, ht, ite_eq_left (by simp only [Fin.val_one]; omega)]
  have hloc : ∀ i : Fin m', c.loc (shiftTwo m' i) = (c.teleport ht).loc i := by
    intro i
    have hfind : ∀ i' : Fin (c.teleport ht).k, decide ((c.teleport ht).pos i' = i)
        = decide (c.pos i' = shiftTwo m' i) := fun i' =>
      decide_eq_decide.mpr (SlotCfg.teleport_pos_iff c ht i' i)
    cases hf : (List.finRange c.k).find? (fun i' : Fin c.k => decide (c.pos i' = shiftTwo m' i)) with
    | none =>
      have hn : (List.finRange (c.teleport ht).k).find? (fun i' : Fin (c.teleport ht).k =>
          decide ((c.teleport ht).pos i' = i)) = none := by
        simp only [hfind]
        exact hf
      rw [SlotCfg.loc_none (c.teleport ht) hn, SlotCfg.loc_none c hf]
      show (if (shiftTwo m' i).val < 2 * c.tele then bellAmp else deadAmp)
        = (if i.val < 2 * t then bellAmp else deadAmp)
      rw [ht, shiftTwo_val]
      by_cases hlt : i.val < 2 * t
      · rw [ite_eq_left hlt, ite_eq_left (by omega)]
      · rw [ite_eq_right hlt, ite_eq_right (by omega)]
    | some i' =>
      have hs : (List.finRange (c.teleport ht).k).find? (fun i' : Fin (c.teleport ht).k =>
          decide ((c.teleport ht).pos i' = i)) = some i' := by
        simp only [hfind]
        exact hf
      rw [SlotCfg.loc_some (c.teleport ht) hs, SlotCfg.loc_some c hf]
      rfl
  have hbij : (∏ i : Fin m', (c.teleport ht).loc i (s (shiftTwo m' i), s' (shiftTwo m' i)))
      = ∏ j ∈ (Finset.univ.erase (1 : Fin (m' + 2))).erase 0, c.loc j (s j, s' j) := by
    apply Finset.prod_bij (fun i _ => shiftTwo m' i)
    · intro i _
      simp
    · intro i₁ _ i₂ _ h
      exact shiftTwo_injective m' h
    · intro j hj
      have hj0 : j ≠ 0 := (Finset.mem_erase.1 hj).1
      have hj1 : j ≠ 1 := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
      have hv1 : j.val ≠ 1 := fun h => hj1 (Fin.val_injective h)
      have hv0 : j.val ≠ 0 := fun h => hj0 (Fin.val_injective h)
      have hjlt := j.isLt
      refine ⟨⟨j.val - 2, by omega⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      simp only [shiftTwo_val]
      omega
    · intro i _
      exact congrFun (hloc i).symm _
  have h01 : (0 : Fin (m' + 2)) ∈ Finset.univ.erase (1 : Fin (m' + 2)) :=
    Finset.mem_erase.2 ⟨Fin.zero_ne_one, Finset.mem_univ _⟩
  simp only [SlotCfg.amp]
  have hA : (∏ j : Fin (m' + 2), c.loc j (s j, s' j))
      = c.loc 1 (s 1, s' 1) * ∏ j ∈ Finset.univ.erase 1, c.loc j (s j, s' j) :=
    prod_erase_split Finset.univ _ _ (Finset.mem_univ _)
  have hB : (∏ j ∈ Finset.univ.erase (1 : Fin (m' + 2)), c.loc j (s j, s' j))
      = c.loc 0 (s 0, s' 0) * ∏ j ∈ (Finset.univ.erase 1).erase 0, c.loc j (s j, s' j) :=
    prod_erase_split _ _ _ h01
  rw [hA, hB, hloc0, hloc1, ← hbij]
  ring

/-! ## The two Bell slots as `bellResource 2` -/

private theorem bellResource_zero_apply (x y : BellHalf 0 × BellHalf 0) :
    (bellResource 0).matrix x y = 1 := by
  rcases x with ⟨⟨⟩, ⟨⟩⟩
  rcases y with ⟨⟨⟩, ⟨⟩⟩
  rfl

@[simp] private theorem twoBellHalfEquiv_apply (x : BellHalf 2) :
    twoBellHalfEquiv x = (x.1, x.2.1) := rfl

/-- The two Bell slots are `bellResource 2` (D15: the product amplitude of the two
Bell pairs, Alice's slot `i` with Bob's slot `i`, as in `amp_teleport`). -/
theorem bellResource_two_eq (R : Type) [Fintype R] [DecidableEq R] (X : CMatrix R) :
    Matrix.kronecker X (bellResource 2).matrix =
      (Matrix.kronecker X (rankOneMatrix (fun bb : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) =>
          bellAmp (bb.1.1, bb.2.1) * bellAmp (bb.1.2, bb.2.2)))).submatrix
        (Equiv.prodCongr (Equiv.refl R) (Equiv.prodCongr twoBellHalfEquiv twoBellHalfEquiv))
        (Equiv.prodCongr (Equiv.refl R) (Equiv.prodCongr twoBellHalfEquiv twoBellHalfEquiv)) := by
  have hbell (x y : BellHalf 2 × BellHalf 2) : (bellResource 2).matrix x y =
      (State.maximallyEntangled (Equiv.refl (Fin 2))).matrix (x.1.1, x.2.1) (y.1.1, y.2.1) *
      (State.maximallyEntangled (Equiv.refl (Fin 2))).matrix (x.1.2.1, x.2.2.1) (y.1.2.1, y.2.2.1) := by
    have hhead : (bellResource 2).matrix x y =
        (State.maximallyEntangled (Equiv.refl (Fin 2))).matrix (x.1.1, x.2.1) (y.1.1, y.2.1) *
        (bellResource 1).matrix (x.1.2, x.2.2) (y.1.2, y.2.2) := rfl
    have htail : (bellResource 1).matrix (x.1.2, x.2.2) (y.1.2, y.2.2) =
        (State.maximallyEntangled (Equiv.refl (Fin 2))).matrix (x.1.2.1, x.2.2.1) (y.1.2.1, y.2.2.1) *
        (bellResource 0).matrix (x.1.2.2, x.2.2.2) (y.1.2.2, y.2.2.2) := rfl
    rw [hhead, htail, bellResource_zero_apply, mul_one]
  have hamp (x : Fin 2 × Fin 2) : (PureVector.maximallyEntangled (Equiv.refl (Fin 2))).amp x
      = if x.1 = x.2 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0 := by
    rw [PureVector.maximallyEntangled_amp]
    simp only [Equiv.refl_apply, Fintype.card_fin, Nat.cast_ofNat]
  have hmax (u v u' v' : Fin 2) :
      (State.maximallyEntangled (Equiv.refl (Fin 2))).matrix (u, v) (u', v') =
        bellAmp (u, v) * star (bellAmp (u', v')) := by
    rw [State.maximallyEntangled_matrix, PureVector.state_matrix_apply, hamp, hamp, bellAmp_eq,
      bellAmp_eq]
  apply Matrix.ext
  intro x y
  obtain ⟨r, bh⟩ := x
  obtain ⟨r', bh'⟩ := y
  unfold Matrix.kronecker
  rw [Matrix.submatrix_apply, Matrix.kronecker_apply, Matrix.kronecker_apply, hbell, hmax, hmax]
  have he (r : R) (bh : BellHalf 2 × BellHalf 2) :
      Equiv.prodCongr (Equiv.refl R) (Equiv.prodCongr twoBellHalfEquiv twoBellHalfEquiv) (r, bh)
        = (r, ((bh.1.1, bh.1.2.1), (bh.2.1, bh.2.2.1))) := rfl
  rw [he, he]
  simp only [rankOneMatrix_apply, star_mul]
  ring

/-! ## Group arithmetic -/

/-- Group of a request: `groupOf θ = ⌊log₂ (1/|θ|)⌋` (junk value `groupOf 0 = 0`). -/
def groupOf (θ : ℝ) : ℕ := Nat.floor (Real.logb 2 (1 / |θ|))

private theorem two_pow_logb {x : ℝ} (hx : 0 < x) : (2 : ℝ) ^ Real.logb 2 x = x :=
  Real.rpow_logb (by norm_num) (by norm_num) hx

/-- `2^{-n} ≤ 1` for every `n`. -/
private theorem half_pow_le_one (n : ℕ) : (1 / 2 : ℝ) ^ n ≤ 1 := by
  rw [← Real.rpow_natCast]
  simpa using Real.rpow_le_rpow_of_exponent_ge (x := 1 / 2) (by norm_num) (by norm_num)
    (show ((0 : ℕ) : ℝ) ≤ (n : ℝ) by exact_mod_cast Nat.zero_le n)

/-- `2^{-·}` is antitone on `ℕ`. -/
private theorem half_pow_antitone {a b : ℕ} (h : a ≤ b) : (1 / 2 : ℝ) ^ b ≤ (1 / 2 : ℝ) ^ a := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge (x := 1 / 2) (by norm_num) (by norm_num)
    (by exact_mod_cast h)

private theorem half_pow_succ_lt (a : ℕ) : (1 / 2 : ℝ) ^ (a + 1) < (1 / 2 : ℝ) ^ a := by
  rw [pow_succ]
  exact mul_lt_of_lt_one_right (pow_pos (by norm_num) a) (by norm_num)

/-- `2^n ≥ 1` for every `n`. -/
private theorem one_le_two_pow (n : ℕ) : (1 : ℝ) ≤ (2 : ℝ) ^ n := by
  have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
    (show ((0 : ℕ) : ℝ) ≤ (n : ℝ) by exact_mod_cast Nat.zero_le n)
  simpa using this

/-- **Deviation from the printed statement.** The design states this for `0 < |θ|`
only, which is false for `|θ| > 1` (`groupOf 2 = 0` while `2 ≤ (1/2)^0` fails).
The hypothesis `|θ| ≤ 1` is added; it holds at every use in the design
(`|x| ≤ 1/2`). -/
theorem groupOf_spec {θ : ℝ} (h0 : 0 < |θ|) (h1 : |θ| ≤ 1) :
    (1 / 2 : ℝ) ^ (groupOf θ + 1) < |θ| ∧ |θ| ≤ (1 / 2 : ℝ) ^ groupOf θ := by
  have hx : 0 < 1 / |θ| := one_div_pos.2 h0
  have hx1 : 1 ≤ 1 / |θ| := (le_div_iff₀ h0).2 (by simpa using h1)
  have hL := two_pow_logb hx
  have hnn : 0 ≤ Real.logb 2 (1 / |θ|) := Real.logb_nonneg (by norm_num) hx1
  have hflo := Nat.floor_le hnn
  have hfhi := Nat.lt_floor_add_one (Real.logb 2 (1 / |θ|))
  have e1 : ((2 : ℝ) ^ (groupOf θ : ℝ)) ≤ 1 / |θ| := by
    rw [← hL]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hflo
  have e2 : (1 / |θ|) < (2 : ℝ) ^ ((groupOf θ : ℝ) + 1) := by
    rw [← hL]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hfhi
  have hcast : (((groupOf θ + 1 : ℕ)) : ℝ) = (groupOf θ : ℝ) + 1 := by push_cast; ring
  have hpow1 : (1 / 2 : ℝ) ^ (groupOf θ + 1) = 1 / (2 : ℝ) ^ ((groupOf θ : ℝ) + 1) := by
    rw [one_div_pow, ← Real.rpow_natCast, hcast]
  have hpow0 : (1 / 2 : ℝ) ^ groupOf θ = 1 / (2 : ℝ) ^ (groupOf θ : ℝ) := by
    rw [one_div_pow, ← Real.rpow_natCast]
  constructor
  · rw [hpow1, div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ h0, mul_comm] at e2
    exact e2
  · rw [hpow0, le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ h0] at e1
    rw [mul_comm]
    exact e1

theorem groupOf_zero : groupOf 0 = 0 := by
  simp [groupOf]

theorem groupOf_pos {θ : ℝ} (h0 : 0 < |θ|) (h1 : |θ| ≤ 1 / 2) : 1 ≤ groupOf θ := by
  have hs := (groupOf_spec h0 (h1.trans (by norm_num))).1
  by_cases hg : groupOf θ = 0
  · rw [hg] at hs
    norm_num at hs
    linarith
  · exact Nat.one_le_iff_ne_zero.2 hg

/-- `groupOf` is determined by its specification. -/
private theorem groupOf_unique {θ : ℝ} (h0 : 0 < |θ|) (hle : |θ| ≤ 1) {n : ℕ}
    (h1 : (1 / 2 : ℝ) ^ (n + 1) < |θ|) (h2 : |θ| ≤ (1 / 2 : ℝ) ^ n) : groupOf θ = n := by
  have hs := groupOf_spec h0 hle
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact absurd (le_trans h2 (half_pow_antitone (show groupOf θ + 1 ≤ n by omega))) (not_le.2 hs.1)
  · exact absurd (le_trans hs.2 (half_pow_antitone (show n + 1 ≤ groupOf θ by omega))) (not_le.2 h1)

private theorem two_pow_mul_half_pow (j n : ℕ) (h : j ≤ n) :
    (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ (n - j) := by
  calc (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ n
      = (2 : ℝ) ^ j * ((1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ (n - j)) := by
        congr 1
        conv_lhs => rw [show n = j + (n - j) by omega]
        exact pow_add (1 / 2 : ℝ) j (n - j)
    _ = ((2 : ℝ) * (1 / 2 : ℝ)) ^ j * (1 / 2 : ℝ) ^ (n - j) := by rw [mul_pow]; ring
    _ = (1 / 2 : ℝ) ^ (n - j) := by rw [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by ring, one_pow, one_mul]

theorem groupOf_doubling {x : ℝ} (h0 : 0 < |x|) (h1 : |x| ≤ 1 / 2) {j : ℕ} (hj : j < groupOf x) :
    groupOf ((2 : ℝ) ^ j * x) = groupOf x - j := by
  have hs := groupOf_spec h0 (h1.trans (by norm_num))
  have habs : |(2 : ℝ) ^ j * x| = (2 : ℝ) ^ j * |x| := by
    rw [abs_mul, abs_of_pos (pow_pos (by norm_num) j)]
  have hpos : 0 < |(2 : ℝ) ^ j * x| := by
    rw [habs]
    positivity
  have hle : |(2 : ℝ) ^ j * x| ≤ 1 := by
    rw [habs]
    calc (2 : ℝ) ^ j * |x| ≤ (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ groupOf x :=
          mul_le_mul_of_nonneg_left hs.2 (pow_nonneg (by norm_num) j)
      _ = (1 / 2 : ℝ) ^ (groupOf x - j) := two_pow_mul_half_pow j (groupOf x) (by omega)
      _ ≤ (1 / 2 : ℝ) ^ 1 := half_pow_antitone (by omega)
      _ ≤ 1 := by norm_num
  refine groupOf_unique hpos hle ?_ ?_
  · rw [habs, show (groupOf x - j) + 1 = (groupOf x + 1) - j by omega,
      ← two_pow_mul_half_pow j (groupOf x + 1) (by omega)]
    exact mul_lt_mul_of_pos_left hs.1 (pow_pos (show (0 : ℝ) < 2 by norm_num) j)
  · rw [habs, ← two_pow_mul_half_pow j (groupOf x) (by omega)]
    exact mul_le_mul_of_nonneg_left hs.2 (pow_nonneg (by norm_num) j)

theorem groupOf_le_of_abs_le_half {x : ℝ} (h0 : 0 < |x|) {j : ℕ} (hj : (2 : ℝ) ^ j * |x| ≤ 1 / 2) :
    j ≤ groupOf x := by
  have hx : |x| ≤ 1 / 2 := by
    calc |x| = 1 * |x| := by ring
      _ ≤ (2 : ℝ) ^ j * |x| := mul_le_mul_of_nonneg_right (one_le_two_pow j) (abs_nonneg x)
      _ ≤ 1 / 2 := hj
  have hs := (groupOf_spec h0 (hx.trans (by norm_num))).1
  by_contra hcon
  have hcon' : groupOf x < j := not_le.1 hcon
  have hsplit : (2 : ℝ) ^ j = (2 : ℝ) ^ (groupOf x + 1) * (2 : ℝ) ^ (j - (groupOf x + 1)) := by
    rw [← pow_add]
    congr 2
    omega
  have hone : ((2 : ℝ) ^ (groupOf x + 1)) * ((1 / 2 : ℝ) ^ (groupOf x + 1)) = 1 := by
    rw [← mul_pow, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by ring, one_pow]
  have hle : (1 : ℝ) ≤ (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ (groupOf x + 1) := by
    rw [hsplit]
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (j - (groupOf x + 1)) := one_le_two_pow _
    calc (1 : ℝ) ≤ ((2 : ℝ) ^ (groupOf x + 1) * (1 / 2 : ℝ) ^ (groupOf x + 1))
          * (2 : ℝ) ^ (j - (groupOf x + 1)) := by rw [hone, one_mul]; exact hpow
      _ = (2 : ℝ) ^ (groupOf x + 1) * (2 : ℝ) ^ (j - (groupOf x + 1))
          * (1 / 2 : ℝ) ^ (groupOf x + 1) := by ring
  have hlt : (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ (groupOf x + 1) < (2 : ℝ) ^ j * |x| :=
    mul_lt_mul_of_pos_left hs (pow_pos (by norm_num) j)
  linarith

/-- The paper's per-gate estimate (I2: the exponent is inverted with respect to v1). -/
theorem request_prob_le {x : ℝ} (h0 : 0 < |x|) (h1 : |x| ≤ 1 / 2) {h : ℕ} (hh : 1 ≤ h)
    (hxh : h ≤ groupOf x) :
    ((2 : ℝ) ^ (groupOf x - h))⁻¹ ≤ (2 : ℝ) ^ (h + 1) * |x| := by
  have _ : 1 ≤ h := hh
  have hs := (groupOf_spec h0 (h1.trans (by norm_num))).1
  have hkey : (2 : ℝ) ^ (h + 1) * (1 / 2 : ℝ) ^ (groupOf x + 1) = (1 / 2 : ℝ) ^ (groupOf x - h) := by
    rw [two_pow_mul_half_pow (h + 1) (groupOf x + 1) (by omega)]
    congr 1
    omega
  rw [show ((2 : ℝ) ^ (groupOf x - h))⁻¹ = (1 / 2 : ℝ) ^ (groupOf x - h) by
    rw [one_div_pow, one_div], ← hkey]
  exact (mul_lt_mul_of_pos_left hs (pow_pos (show (0 : ℝ) < 2 by norm_num) (h + 1))).le

theorem tele_request_prob_le {x : ℝ} (h0 : 0 < |x|) (h1 : |x| ≤ 1 / 2) :
    (2 : ℝ)⁻¹ ^ groupOf x ≤ 2 * |x| := by
  have hs := (groupOf_spec h0 (h1.trans (by norm_num))).1
  have hhalf : (2 : ℝ)⁻¹ ^ groupOf x = (1 / 2 : ℝ) ^ groupOf x := by
    rw [inv_pow, one_div_pow, one_div]
  have hsplit : (1 / 2 : ℝ) ^ groupOf x = 2 * (1 / 2 : ℝ) ^ (groupOf x + 1) := by
    rw [pow_succ]
    ring
  rw [hhalf, hsplit]
  exact (mul_lt_mul_of_pos_left hs (show (0 : ℝ) < 2 by norm_num)).le

/-! ## The stock list -/

/-- The largest group occurring in the gate list. -/
def hmax {a b : Type} (gates : List (Gate a b)) : ℕ :=
  gates.foldr (fun g acc => max acc (groupOf g.1)) 0

theorem hmax_spec {a b : Type} (gates : List (Gate a b)) : ∀ g ∈ gates, groupOf g.1 ≤ hmax gates := by
  induction gates with
  | nil =>
      intro g hg
      simp at hg
  | cons g gs ih =>
      intro g' hg'
      simp only [List.mem_cons] at hg'
      rcases hg' with rfl | hg'
      · simp only [hmax, List.foldr_cons]
        exact le_max_right _ _
      · exact le_trans (ih g' hg') (by simp only [hmax, List.foldr_cons]; exact le_max_left _ _)

/-- The stock: `reserve M h` pairs of angle `2^{-h}` for each `1 ≤ h ≤ hmax gates`. -/
def stockList {a b : Type} (M : ℝ) (gates : List (Gate a b)) : List ℕ :=
  (List.range (hmax gates)).flatMap (fun i => List.replicate (reserve M (i + 1)) (i + 1))

private theorem stockList_count_aux (M : ℝ) (h : ℕ) : ∀ n : ℕ,
    ((List.range n).flatMap (fun i => List.replicate (reserve M (i + 1)) (i + 1))).count h
      = if 1 ≤ h ∧ h ≤ n then reserve M h else 0 := by
  intro n
  induction n with
  | zero =>
      rw [List.range_zero, List.flatMap_nil, List.count_nil]
      by_cases hh : 1 ≤ h ∧ h ≤ 0
      · exact absurd hh.2 (by omega)
      · rw [ite_eq_right hh]
  | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.count_append, ih,
        List.count_replicate]
      simp only [beq_iff_eq]
      by_cases hhn : n + 1 = h
      · subst hhn
        rw [ite_eq_left rfl]
        have hnl : ¬ (1 ≤ n + 1 ∧ n + 1 ≤ n) := fun hh => by omega
        rw [ite_eq_right hnl, zero_add]
        have h2 : 1 ≤ n + 1 ∧ n + 1 ≤ n + 1 := ⟨by omega, le_rfl⟩
        exact (ite_eq_left h2).symm
      · rw [ite_eq_right hhn, add_zero]
        by_cases hh : 1 ≤ h ∧ h ≤ n
        · rw [ite_eq_left hh, ite_eq_left ⟨hh.1, by omega⟩]
        · rw [ite_eq_right hh]
          by_cases hh' : 1 ≤ h ∧ h ≤ n + 1
          · exact absurd ⟨hh'.1, (show h ≤ n by omega)⟩ hh
          · rw [ite_eq_right hh']

theorem stockList_count {a b : Type} (M : ℝ) (gates : List (Gate a b)) {h : ℕ}
    (hh : 1 ≤ h) (hH : h ≤ hmax gates) : (stockList M gates).count h = reserve M h := by
  rw [stockList]
  exact (stockList_count_aux M h _).trans (ite_eq_left ⟨hh, hH⟩)

theorem stockList_count_of_gt {a b : Type} (M : ℝ) (gates : List (Gate a b)) {h : ℕ}
    (hH : hmax gates < h) : (stockList M gates).count h = 0 := by
  rw [stockList]
  refine (stockList_count_aux M h _).trans (ite_eq_right fun hh => ?_)
  omega

/-! ## The first alive pair of a group -/

/-- First alive pair of group `h`, if any. -/
def SlotCfg.findGroup {m : ℕ} (c : SlotCfg m) (h : ℕ) : Option (Fin c.k) :=
  if hq : ∃ q, c.ang q = (1 / 2 : ℝ) ^ h then some (Classical.choose hq) else none

theorem SlotCfg.findGroup_some {m : ℕ} {c : SlotCfg m} {h : ℕ} {q : Fin c.k}
    (hq : c.findGroup h = some q) : c.ang q = (1 / 2 : ℝ) ^ h := by
  rw [SlotCfg.findGroup] at hq
  by_cases hx : ∃ q, c.ang q = (1 / 2 : ℝ) ^ h
  · rw [dite_eq_left hx] at hq
    rw [← Option.some.inj hq]
    exact Classical.choose_spec hx
  · rw [dite_eq_right hx] at hq
    exact absurd hq (by simp)

theorem SlotCfg.findGroup_none {m : ℕ} {c : SlotCfg m} {h : ℕ} (hq : c.findGroup h = none) :
    ∀ q, c.ang q ≠ (1 / 2 : ℝ) ^ h := by
  rw [SlotCfg.findGroup] at hq
  by_cases hx : ∃ q, c.ang q = (1 / 2 : ℝ) ^ h
  · rw [dite_eq_left hx] at hq
    exact absurd hq (by simp)
  · intro q hq'
    exact hx ⟨q, hq'⟩

/-! ## Examples (regression checks, acceptance item 6) -/

/-- The two-gate list of the examples: angles `1/4` and `1/16`. -/
private def exampleGates : List (Gate Unit Unit) := [(1 / 4, 0, 0), (1 / 16, 0, 0)]

private theorem groupOf_quarter : groupOf (1 / 4) = 2 := by
  refine groupOf_unique (by norm_num) (by norm_num) ?_ ?_ <;> norm_num

private theorem groupOf_sixteenth : groupOf (1 / 16) = 4 := by
  refine groupOf_unique (by norm_num) (by norm_num) ?_ ?_ <;> norm_num

example : groupOf (-1 / 16) = 4 := by
  refine groupOf_unique (by norm_num) (by norm_num) ?_ ?_ <;> norm_num

private theorem exampleGates_hmax : hmax exampleGates = 4 := by
  show max (max 0 (groupOf (1 / 16))) (groupOf (1 / 4)) = 4
  rw [groupOf_quarter, groupOf_sixteenth]
  norm_num

/-- The reservations for `M = 1`: `reserve 1 h = 400 · 2^h`, `teleReserve 1 = 400`. -/
example : reserve 1 0 = 400 := by norm_num [reserve, C1']

example : reserve 1 1 = 800 := by norm_num [reserve, C1']

example : reserve 1 2 = 1600 := by norm_num [reserve, C1']

example : reserve 1 4 = 6400 := by norm_num [reserve, C1']

example : teleReserve 1 = 400 := by norm_num [teleReserve, C1']

/-- The stock for `M = 1` and the two-gate list has `reserve 1 h` pairs of group
`h` for `h = 1, …, 4` and none above. -/
example : (stockList 1 exampleGates).count 1 = 800 := by
  rw [stockList_count 1 exampleGates (by norm_num) (by norm_num [exampleGates_hmax])]
  norm_num [reserve, C1']

example : (stockList 1 exampleGates).count 2 = 1600 := by
  rw [stockList_count 1 exampleGates (by norm_num) (by norm_num [exampleGates_hmax])]
  norm_num [reserve, C1']

example : (stockList 1 exampleGates).count 4 = 6400 := by
  rw [stockList_count 1 exampleGates (by norm_num) (by norm_num [exampleGates_hmax])]
  norm_num [reserve, C1']

example : (stockList 1 exampleGates).count 5 = 0 := by
  rw [stockList_count_of_gt 1 exampleGates (by norm_num [exampleGates_hmax])]

end

end Decoupling.LOCC
