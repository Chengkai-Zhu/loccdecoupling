import Decoupling.Achievability.UniversalReduction

/-!
# The three error terms in Eq. `sm:eq:power`

The gate compiler works at tolerance `exp (-2h)`. We compare that tolerance
with the dyadic one before absorbing any errors into the final constants.
-/

open QIT QIT.TensorPower Matrix Decoupling.LOCC Decoupling.Representation
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Decoupling.Achievability

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {r n h s : ℕ} {D : Mat r} {C : PolarControl r} {p : ℝ}

private theorem dyadic_exp (h : ℕ) :
    ((2 : ℝ)^(h+1))⁻¹ = Real.exp (-(((h : ℝ) + 1) * Real.log 2)) := by
  rw [Real.exp_neg, ← Nat.cast_add_one, Real.exp_nat_mul, Real.exp_log (by norm_num)]

/-- A single Bell coefficient suffices for every retained length, control
size and support isometry. The failure probability comes from the actual
compressed extension of the canonical purification. -/
theorem finiteControl_power (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    ∃ K : ℕ, ∀ {r s h : ℕ} {D : Mat r} {C : PolarControl r} {p : ℝ}
      (ρ : State (a × b)) (E : Matrix (a × b) (Fin r) ℂ), Eᴴ * E = 1 →
      E * (D * D) * Eᴴ = ρ.matrix → 2 ≤ r → 1 ≤ h → 1 ≤ s →
      D.PosSemidef → (D * D).trace = 1 → ∀ F : FiniteControl r (s+h) s D C p,
      ∃ (ω : State (Word r s × (TensorPower a (s+h) × TensorPower b (s+h))))
        (P : MultiRoundLOCC (TensorPower a (s+h) × BellHalf (K*h))
          (TensorPower b (s+h) × BellHalf (K*h)) (TensorPower a (s+h)) (TensorPower b (s+h))),
        ω.marginalA.matrix = tensorPowMatrixPi (D * D) s ∧
        ω.marginalB = (ρ.tensorPowerBipartite (s+h)).canonicalPurification.state.marginalA ∧
        P.maxBellCost ≤ K*h ∧ protocolError (K*h) P (ρ.tensorPowerBipartite (s+h)) ≤
          2 * occupiedFailure h D C ω + 4 * Real.sqrt (F.cutMass h) + ((2 : ℝ)^(h+1))⁻¹ := by
  obtain ⟨K,hK⟩ := finiteControl_protocol (controlCost a b) (ceilLog2 (Fintype.card b))
  refine ⟨K,?_⟩
  intro r s h D C p ρ E hE hρ hr hh hs hD ht F
  let ξ := ρ.tensorPowerBipartite (s+h)
  obtain ⟨ω,hω,hR,hin⟩ := exists_finiteInput ρ E hE D hρ s h F.g ξ.canonicalPurification.state
    (State.ext ξ.canonicalPurification_purifies)
  obtain ⟨t,hT,τ,post,hpost,hout⟩ := decoderWiring_exists ρ E hE hh F
  obtain ⟨H,L,hH,hb,hl,he⟩ := cut_action E hE F.x (n := s+h) (h := h)
    (by omega) (by omega) s
  have hpost' : BellRealizable t (post.comp L) := by
    simpa only [zero_add] using hl.thenChannel hpost
  have hi : FiniteControlEstimate ξ t (controlCost a b * h)
      (2 * occupiedFailure h D C ω + 4 * Real.sqrt (F.cutMass h)) := by
    refine finiteControlEstimate_of_generator _ (by omega) (by omega) H hH hb _
      (post.comp L) (finitePre_free a b s h F.g) hpost' ?_
    dsimp only
    rw [id_prod_comp_map]
    unfold controlledOutput
    dsimp only
    simp only [Channel.applyState, hin]
    rw [he _ F.g ω, hout]
    let R := TensorPower a (s+h) × TensorPower b (s+h)
    let U := Channel.reindex (Equiv.prodComm R R)
    have hswap (X : CMatrix R) : Matrix.kronecker ω.marginalB.matrix X =
        U.map (Matrix.kronecker X ω.marginalB.matrix) := by
      ext i j
      unfold U
      rw [reindex_map_apply]
      exact mul_comm _ _
    have hcut := finiteDecoder_cut_error_le hr hh hs hD ht F (physicalSupport (s+h) E)
      (physicalSupport_isometry _ E hE) τ ω hω
    rw [physicalSupport_target _ E ρ _ hρ] at hcut
    have hfinal := (traceNorm_channel_map_le' U _).trans hcut
    rw [map_sub, ← hswap, hR] at hfinal
    exact hfinal
  obtain ⟨P,hP,herr⟩ := hK _ _ ξ h t hh hT _ hi (K*h) le_rfl
  refine ⟨ω,P,hω,hR,hP,herr.trans ?_⟩
  rw [add_comm, dyadic_exp]
  apply add_le_add_right
  apply Real.exp_le_exp.mpr
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith

/-- Keep the three constants visible while passing to one exponential rate. -/
theorem finite_power_rate (F : FiniteControl r n s D C p) (hp : 0 < p)
    (hh : 1 ≤ h) (hn : h ≤ n) {q A : ℝ} (hA : 0 ≤ A) (hq : q ≤ A * directionRate p h n) :
    2 * q + 4 * Real.sqrt (F.cutMass h) + ((2 : ℝ)^(h+1))⁻¹ ≤
      (2*A + 4*Real.sqrt ((2 : ℝ)^(r*r-1)) + 1) *
        Real.exp (-min (decoderRate p) (Real.log 2) * (h : ℝ)^2 / n) := by
  let c := min (decoderRate p) (Real.log 2)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hh' : (h : ℝ) ≤ n := by exact_mod_cast hn
  rw [add_mul, one_mul, dyadic_exp]
  apply add_le_add ((finite_error_rate F (by omega) hp hA hq).trans ?_)
  · apply Real.exp_le_exp.mpr
    rw [le_div_iff₀ hn']
    have hsq : (h : ℝ)^2 ≤ ((h : ℝ) + 1) * n := by
      nlinarith [mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg h)]
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hc : c ≤ Real.log 2 := min_le_right _ _
    have hle := (mul_le_mul_of_nonneg_right hc (sq_nonneg (h : ℝ))).trans
      (mul_le_mul_of_nonneg_left hsq hlog.le)
    change _ ≤ -c * _
    linarith
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (sq_nonneg _)) hn'.le

end Decoupling.Achievability
