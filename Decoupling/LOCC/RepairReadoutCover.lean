import Decoupling.LOCC.RepairCascadeScheduleCost
import Decoupling.LOCC.RepairIID

/-!
# From a finite covering readout to an arbitrarily small readout rate

Use consecutive full blocks and shift the last block left to fit. Overlap
is allowed in the cover. At half the requested rate, even the extra full
block fits within the rounded Bell budget. The schedule's error limit
controls the sum of the probabilities of bad blocks.
-/

open QIT Filter
open scoped Topology

namespace Decoupling.LOCC
noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Cover every site with full blocks, allowing a repeat of the last block
when the length is an exact multiple of the block size. -/
theorem exists_repairReadoutCover {n m : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    ∃ e : Fin (n / m + 1) → (Fin m ↪ Fin n), ∀ u, ∃ j v, e j v = u := by
  let start (j : Fin (n / m + 1)) := min (j.val * m) (n-m)
  let e (j : Fin (n / m + 1)) : Fin m ↪ Fin n :=
    { toFun := fun v ↦ ⟨start j + v.val, by
        have h : start j ≤ n - m := min_le_right _ _
        omega⟩
      inj' := by
        intro x y h
        exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)) }
  refine ⟨e, fun u ↦ ?_⟩
  let j : Fin (n / m + 1) := ⟨u.val / m, Nat.lt_succ_of_le (Nat.div_le_div_right u.isLt.le)⟩
  have hlow : start j ≤ u.val :=
    (min_le_left _ _).trans (Nat.div_mul_le_self u.val m)
  have hhi : u.val < start j + m := by
    have hd := Nat.div_add_mod' u.val m
    have hr := Nat.mod_lt u.val hm
    change u.val < min (u.val / m * m) (n - m) + m
    omega
  exact ⟨j,⟨u.val - start j, by omega⟩,Fin.ext (Nat.add_sub_of_le hlow)⟩

/-- The scheduled block fits at every positive output length. -/
theorem RepairCascadeSchedule.block_le_length {f : ℕ → ℕ} {g : ℝ}
    (S : RepairCascadeSchedule f g) {n : ℕ} (hn : 0 < n) : S.m (S.stage n) ≤ n := by
  refine le_trans ?_ (S.stage_bounds n hn).1
  rw [sq]
  exact Nat.le_mul_of_pos_right _ (S.m_pos _)

/-- A full cover at half rate fits the rounded target budget. -/
theorem RepairCascadeSchedule.cover_budget {f : ℕ → ℕ} {g : ℝ}
    (S : RepairCascadeSchedule f (g/2)) (hg : 0 < g) {n : ℕ} (hn : 0 < n) :
    (n / S.m (S.stage n) + 1) * S.c (S.stage n) ≤ ⌈g * n⌉₊ := by
  let i := S.stage n
  let t := n / S.m i + 1
  have hsize : t * S.m i ≤ 2 * n := by
    rw [show t = n / S.m i + 1 from rfl, Nat.succ_mul, two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) (S.block_le_length hn)
  have hs : (t : ℝ) * S.m i ≤ 2 * (n : ℝ) := by exact_mod_cast hsize
  have hb : ((t * S.c i : ℕ) : ℝ) ≤ (⌈g * n⌉₊ : ℝ) := calc
    _ = (t : ℝ) * S.c i := Nat.cast_mul _ _
    _ ≤ (t : ℝ) * (g/2 * S.m i) := mul_le_mul_of_nonneg_left (S.cost_le i) (by positivity)
    _ = g/2 * (t * (S.m i : ℝ)) := by ring
    _ ≤ g/2 * (2 * n) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = g * n := by ring
    _ ≤ _ := Nat.le_ceil _
  exact Nat.cast_le.mp hb

theorem IIDReadoutAt.pad {P : CMatrix (a × b)} {ω : State (a × b)}
    {n B D : ℕ} {ε : ℝ} (h : IIDReadoutAt P ω n B ε) (hBD : B ≤ D) :
    IIDReadoutAt P ω n D ε := by
  intro k F hF
  obtain ⟨G,hG,he⟩ := h k F hF
  obtain ⟨T,hT,hEq⟩ := hG.protocol (Nat.add_le_add_right hBD k)
  exact ⟨G,hEq ▸ BellRealizable.effective T hT,he⟩

/-- The empty word is the only possible outcome at length zero. -/
theorem iidReadoutAt_zero (P : CMatrix (a × b)) (ω : State (a × b)) {ε : ℝ} (hε : 0 ≤ ε) :
    IIDReadoutAt P ω 0 0 ε := by
  intro k F hF
  refine ⟨F 0, by simpa using hF 0, ?_⟩
  have h0 : repairPattern P (0 : Fin 0 → Fin 2) = 1 := by
    rw [repairPattern, ← pattern_tensor_one a b 0]
    exact congrArg RepairRankCut.tensor (funext fun i ↦ Fin.elim0 i)
  have hu : (Finset.univ : Finset (Fin 0 → Fin 2)) = {0} := by
    ext x
    exact ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim _ _), fun _ ↦ Finset.mem_univ _⟩
  rw [iidContinuation, hu, Finset.sum_singleton, h0, Matrix.one_mul, Matrix.mul_one, sub_self]
  simpa using hε

theorem RepairCascadeSchedule.cover_error_vanish {f : ℕ → ℕ} {g : ℝ}
    (S : RepairCascadeSchedule f g) :
    Tendsto (fun n : ℕ ↦ ((n / S.m (S.stage n) + 1 : ℕ) : ℝ) * S.q (S.stage n))
      atTop (𝓝 0) := by
  have hlim := S.error_vanish.const_mul 2
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun n ↦ mul_nonneg (Nat.cast_nonneg _)
    (S.q_pos _).le) ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with n hn
  have ht : n / S.m (S.stage n) + 1 ≤ 2 * n := by
    have h := Nat.div_le_self n (S.m (S.stage n))
    omega
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (S.q_pos _).le

/-- Covers supply the full asymptotic readout criterion. No divisibility
assumption or independent-block hypothesis is imposed on the cover. -/
theorem groverIIDReadout_of_cover
    (h : ∀ (P : CMatrix (a × b)), P.IsHermitian → P * P = P →
      ∀ (ω : State (a × b)) {g : ℝ}
        (S : RepairCascadeSchedule
          (fun B ↦ RepairGrover.iterations B 1 * repairOracleBudget b B +
            repairOracleBudget b 1) g)
        (i : ℕ) {n t : ℕ}, 0 < n → ∀ e : Fin t → (Fin (S.m i) ↪ Fin n),
          (∀ u, ∃ j v, e j v = u) → ((1-P)*ω.matrix).trace.re ≤ S.q 0 →
            IIDReadoutAt P ω n (t * S.c i)
              (2 * Real.sqrt ((t:ℝ) * S.q i) + (t:ℝ) * S.q i)) :
    GroverIIDReadout a b := by
  intro P hp hi g hg
  obtain ⟨S⟩ := exists_repairCascadeSchedule b (repairOracleBudget b 1) (half_pos hg)
  refine ⟨min (S.q 0) (1/16), lt_min (S.q_pos 0) (by norm_num), min_le_right _ _, ?_⟩
  intro p _ hδ ω hω
  let D (n : ℕ) := ⌈g * n⌉₊
  let t (n : ℕ) := n / S.m (S.stage n) + 1
  let z (n : ℕ) := (t n : ℝ) * S.q (S.stage n)
  refine ⟨D,fun n ↦ 2 * Real.sqrt (z n) + z n,?_,?_,?_⟩
  · have hc : Tendsto (fun n : ℕ ↦ (D n : ℝ) / n) atTop (𝓝 g) :=
      (tendsto_nat_ceil_mul_div_atTop hg.le).comp tendsto_natCast_atTop_atTop
    have hlim := hc.sub_const g
    rw [sub_self] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    field_simp
  · have hl : Tendsto z atTop (𝓝 0) := S.cover_error_vanish
    simpa using (hl.sqrt.const_mul 2).add hl
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hz : 0 ≤ z 0 := mul_nonneg (Nat.cast_nonneg _) (S.q_pos _).le
    have hd : D 0 = 0 := by simp [D]
    rw [hd]
    exact iidReadoutAt_zero P ω (by positivity)
  obtain ⟨e,he⟩ := exists_repairReadoutCover (S.m_pos _) (S.block_le_length hn)
  have hm := hω.trans (hδ.le.trans (min_le_left _ _))
  exact (h P hp hi ω S (S.stage n) hn e he hm).pad (S.cover_budget hg hn)

end
end Decoupling.LOCC
