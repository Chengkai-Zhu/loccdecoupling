import Decoupling.LOCC.ConversionColumnProtocol
import Decoupling.LOCC.MixedRepairSchedule

open Filter
open scoped Topology
open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

theorem ConversionStep.repeatBlock {m : ℕ} {ρ : State (a × b)} {σ : State (c × d)}
    (h : ConversionStep 0 0 (ρ.tensorPowerBipartite m) σ) (N : ℕ) :
    ConversionStep 0 0 (ρ.tensorPowerBipartite (m*N)) (σ.tensorPowerBipartite N) := by
  induction N with
  | zero =>
    rw [Nat.mul_zero]
    exact ConversionStep.layout (Equiv.refl PUnit) (Equiv.refl PUnit) (by apply State.ext; rfl)
  | succ N ih =>
    rw [Nat.mul_succ, Nat.add_comm]
    have h' := ConversionStep.before _ _ (mixedRepair_split ρ m (m*N)) (h.tensor ih)
    rw [add_zero, add_zero] at h'
    exact h'

theorem conversion_column_exp {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ Real.exp (-c * (repairBlockSize n : ℝ)^2 / n)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ)/3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ)/3)).comp tendsto_natCast_atTop_atTop
  have hsq : Tendsto (fun n : ℕ ↦ (repairBlockSize n : ℝ)^2 / n) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hpow
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have he : (n : ℝ)^((1 : ℝ)/3) * n = ((n : ℝ)^((2 : ℝ)/3))^2 := by
      rw [sq, ← Real.rpow_add hn', ← Real.rpow_add_one hn'.ne']
      norm_num
    rw [le_div_iff₀ hn', he]
    exact pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _
  have hneg := (tendsto_const_mul_atBot_of_neg (r := -c) (by linarith)).mpr hsq
  simpa only [Function.comp_def, mul_div_assoc] using Real.tendsto_exp_atBot.comp hneg

/-- First fix the entire marginal block. Then send the number of repetitions
to infinity. Neither K nor the exponential constants need be uniform in μ. -/
theorem conversionColumnFamily {m q : ℕ} (ρ : State (a × b)) (μ : State (c × d))
    (hf : eqFree μ) (hq : 1 ≤ q) (ω : State (TensorPower c q × TensorPower d q))
    (hw : ∀ i : Fin q, pairMarginal c d i ω = μ)
    (hp : ConversionStep 0 0 (ρ.tensorPowerBipartite m) ω) :
    ∃ (B : ℕ → ℕ) (δ : ℕ → ℝ),
      Tendsto (fun N ↦ (B N : ℝ) / N) atTop (𝓝 0) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ N, 1 ≤ N → ConversionStep (B N) (δ N)
        (ρ.tensorPowerBipartite (m*N)) (μ.tensorPowerBipartite (q*N)) := by
  obtain ⟨K,C,c,_,hc,hs⟩ := conversionColumns_of_eqFree μ hf
  refine ⟨fun N ↦ (q-1)*K*repairBlockSize N,
    fun N ↦ ((q-1 : ℕ) : ℝ)*C*Real.exp (-c*(repairBlockSize N : ℝ)^2/N), ?_, ?_, ?_⟩
  · simpa only [Nat.cast_mul, mul_div_assoc, mul_zero] using
      repairBlockSize_ratio_tendsto_zero.const_mul (((q-1 : ℕ) : ℝ)*K)
  · simpa only [mul_zero] using (conversion_column_exp hc).const_mul (((q-1 : ℕ) : ℝ)*C)
  intro N hN
  have hpos : 1 ≤ repairBlockSize N := by
    have : 0 < N := hN
    unfold repairBlockSize
    exact Nat.ceil_pos.mpr (by positivity)
  simpa only [zero_add] using (hp.repeatBlock N).trans
    (hs q N _ hq hpos (repairBlockSize_le_self N) ω hw)

end
end Decoupling.LOCC
