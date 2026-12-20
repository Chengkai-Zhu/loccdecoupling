import Decoupling.LOCC.RepairReadoutCascade
import Decoupling.LOCC.RepairReadoutCover
import Decoupling.LOCC.RepairIIDConversion

/-! Collective sparse measurement on every fixed IID input. The exact
test on good sectors treats off-diagonal matrix blocks explicitly. -/
open QIT Matrix
namespace Decoupling.LOCC
noncomputable section
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {n B : ℕ} {P : CMatrix (a × b)}

/-- A plan that identifies every word in a set implements the measurement
exactly on their joint span, including coherent superpositions. -/
theorem ReadoutPlan.exact_on_span (hp : P.IsHermitian) (hi : P * P = P)
    {s : Finset (Fin n → Fin 2)} {c : ℕ}
    (h : ReadoutPlan P c (fun _ _ ↦ True) (fun x r ↦ x ∈ s → r = x))
    (Z : CMatrix (TensorPower a n × TensorPower b n)) (k : ℕ)
    (F : (Fin n → Fin 2) → Channel (TensorPower a n × TensorPower b n)
      (TensorPower a n × TensorPower b n)) (hF : ∀ x, BellRealizable k (F x)) :
    ∃ G, BellRealizable (c+k) G ∧
      G.map (repairGoodProjection P s * Z * repairGoodProjection P s) =
        ∑ x ∈ s, (F x).map (repairPattern P x * Z * repairPattern P x) := by
  obtain ⟨G,hG,hg⟩ := h 0 k F hF
  refine ⟨G,hG,?_⟩
  have h0 (x : Fin n → Fin 2) : 0 ≤ x := fun i ↦ Fin.zero_le (x i)
  have cross (x y : Fin n → Fin 2) (hx : x ∈ s) (hy : y ∈ s) :
      G.map (repairPattern P x * Z * repairPattern P y) =
        if x = y then (F x).map (repairPattern P x * Z * repairPattern P y) else 0 := by
    refine hg x y _ _ ?_ ?_ (h0 x) (h0 y) True.intro True.intro ?_ ?_
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, repairPattern_idempotent P hi]
    · have hstar : (repairPattern P y)ᴴ = repairPattern P y := repairPattern_star P hp y
      rw [Matrix.conjTranspose_mul, hstar, ← Matrix.mul_assoc, repairPattern_idempotent P hi]
    · by_cases he : x = y
      · exact Or.inl he
      · exact Or.inr (ite_eq_right he)
    · intro r _ _ _ rx ry
      rw [ite_eq_left ((rx hx).symm.trans (ry hy)), rx hx]
  unfold repairGoodProjection
  rw [Finset.sum_mul, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.mul_sum, map_sum]
  rw [Finset.sum_eq_single_of_mem x hx]
  · rw [cross x x hx hx, ite_eq_left rfl]
  · intro y hy hyx
    rw [cross x y hx hy, ite_eq_right hyx.symm]

/-- The finite readout budget includes all tests, including those on
overlapping end tiles. The continuation cost is charged separately. -/
theorem iidReadoutAt_cover (hp : P.IsHermitian) (hi : P * P = P) (ω : State (a × b))
    {g : ℝ} (S : RepairCascadeSchedule (readoutSearchCost b) g) (i : ℕ) {t : ℕ}
    (hn : 0 < n) (e : Fin t → (Fin (S.m i) ↪ Fin n))
    (hc : ∀ u, ∃ j v, e j v = u) (hω : ((1-P)*ω.matrix).trace.re ≤ S.q 0) :
    IIDReadoutAt P ω n (t * S.c i) (2 * Real.sqrt ((t:ℝ) * S.q i) + (t:ℝ) * S.q i) :=
  iidReadoutAt_of_good P hp hi ω n _ _ (cascadeGoodSet_mass S i e P hp hi ω hω)
    ((readoutPlan_cover hn hp hi S i e hc).exact_on_span hp hi (ω.tensorPowerBipartite n).matrix)

/-- A vanishing-error sparse measurement with arbitrarily small positive
Bell rate, for an arbitrary fixed IID input obeying the density bound. -/
theorem groverIIDReadout (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    GroverIIDReadout a b :=
  groverIIDReadout_of_cover fun _ hp hi ω _ S i _ _ hn e hc hω ↦
    iidReadoutAt_cover hp hi ω S i hn e hc hω

/-- A proof of the conversion theorem through collective measurement. -/
theorem mixedConversion_via_readout {c d : Type} [Fintype c] [DecidableEq c]
    [Fintype d] [DecidableEq d] (ρ : State (a × b)) (σ : State (c × d))
    (hED : 0 < distillableEntanglement ρ) : ConversionTheoremConclusion ρ σ :=
  mixedConversion_of_iidReadout (groverIIDReadout c d) ρ σ hED

end
end Decoupling.LOCC
