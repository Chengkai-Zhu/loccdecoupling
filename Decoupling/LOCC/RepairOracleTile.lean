import Decoupling.LOCC.MixedRepairSchedule

/-!
# Tiling a growing repair block at every output length

At length m, use the chosen approximate protocol on each complete block.
The unused suffix is discarded and prepared exactly. The resulting bound
holds uniformly on arbitrary inputs by contractivity.
-/

open Filter QIT
open scoped Topology
namespace Decoupling.LOCC
noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

theorem ConversionStep.tileCopies {μ σ : State (a × b)} {q k : ℕ} {ε : ℝ}
    (h : ConversionStep k ε (μ.tensorPowerBipartite q) (σ.tensorPowerBipartite q)) (r : ℕ) :
    ConversionStep (r*k) (r*ε) (μ.tensorPowerBipartite (r*q))
      (σ.tensorPowerBipartite (r*q)) := by
  induction r with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_mul, Nat.cast_zero, zero_mul]
    exact ConversionStep.layout (Equiv.refl PUnit) (Equiv.refl PUnit) (by apply State.ext; rfl)
  | succ r ih =>
    rw [Nat.succ_mul, Nat.succ_mul, Nat.cast_succ, add_mul, one_mul]
    exact ConversionStep.before _ _ (mixedRepair_split μ (r*q) q)
      ((ih.tensor h).after _ _ (bipartiteProd_join σ (r*q) q))

theorem repairOracleTile_finite (μ σ : State (a × b)) {g : ℝ} (hg : 0 < g)
    (m : ℕ) {q k : ℕ} {ε : ℝ} (hq : 0 < q) (hk : (k : ℝ) ≤ g * q)
    (hs : ConversionStep k ε (μ.tensorPowerBipartite q) (σ.tensorPowerBipartite q)) :
    ConversionStep (⌈g * m⌉₊ + q * repairTeleportationCost a b) (m*ε)
      (μ.tensorPowerBipartite m) (σ.tensorPowerBipartite m) := by
  let r := m / q
  have hr : r * q ≤ m := Nat.div_mul_le_self m q
  have hrem : r * q + m % q = m := Nat.div_add_mod' m q
  obtain ⟨G, hg', he⟩ := exists_repair_padding σ hrem
  have ht : ConversionStep (m % q * repairTeleportationCost a b) 0
      (σ.tensorPowerBipartite (r*q)) (σ.tensorPowerBipartite m) :=
    ⟨G, hg', by rw [he]; simp⟩
  have hb : r*k ≤ ⌈g * m⌉₊ := by
    have ha : (r : ℝ) * q ≤ m := by exact_mod_cast hr
    have hc : ((r*k : ℕ) : ℝ) ≤ (⌈g * m⌉₊ : ℝ) := calc
      _ = (r : ℝ) * k := Nat.cast_mul _ _
      _ ≤ (r : ℝ) * (g * q) := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = g * (r * (q : ℝ)) := by ring
      _ ≤ g * m := mul_le_mul_of_nonneg_left ha hg.le
      _ ≤ _ := Nat.le_ceil _
    exact_mod_cast hc
  have hc := ((ConversionStep.trimSource μ hr).trans (hs.tileCopies r)).trans ht
  simp only [zero_add, add_zero] at hc
  obtain ⟨F, hf, herr⟩ := hc
  obtain ⟨T, hT, hF⟩ := hf.protocol
    (Nat.add_le_add hb (Nat.mul_le_mul_right _ (Nat.mod_lt m hq).le))
  refine ⟨F, hF ▸ BellRealizable.effective T hT, herr.trans ?_⟩
  obtain ⟨A, _, hA⟩ := hs
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_le_self m q : (r : ℝ) ≤ m)
    ((State.traceNormDistance_nonneg _ _).trans hA)

theorem repairOracleTile (μ σ : State (a × b)) (g : ℝ) (hg : 0 < g)
    (q K : ℕ → ℕ) (ε : ℕ → ℝ) (hq : ∀ m, 0 < q m)
    (hK : ∀ m, (K m : ℝ) ≤ g * q m)
    (hq0 : Tendsto (fun m : ℕ ↦ (q m : ℝ) / m) atTop (𝓝 0))
    (he : Tendsto (fun m : ℕ ↦ (m : ℝ) * ε m) atTop (𝓝 0))
    (hs : ∀ m, ConversionStep (K m) (ε m)
      (μ.tensorPowerBipartite (q m)) (σ.tensorPowerBipartite (q m))) :
    MixedRepair μ σ g := by
  choose A hA hδ using fun m ↦ repairOracleTile_finite μ σ hg m (hq m) (hK m) (hs m)
  refine ⟨fun m ↦ ⌈g * m⌉₊ + q m * repairTeleportationCost a b, A, _, hA, ?_, he, ?_⟩
  · have hc : Tendsto (fun m : ℕ ↦ (⌈g * m⌉₊ : ℝ) / m) atTop (𝓝 g) :=
      (tendsto_nat_ceil_mul_div_atTop hg.le).comp tendsto_natCast_atTop_atTop
    have hlim := (hc.add (hq0.mul_const (repairTeleportationCost a b : ℝ))).sub_const g
    rw [zero_mul, add_zero, sub_self] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    push_cast
    field_simp
  · intro m ν
    exact (conversion_triangle _ ((A m).applyState (μ.tensorPowerBipartite m)) _).trans
      (add_le_add (conversion_contract _ _ _) (hδ m))

end
end Decoupling.LOCC
