import Decoupling.LOCC.BellComposition
import Decoupling.LOCC.GateSimulationComplex
import Decoupling.LOCC.ExactReplacementBlock
import Decoupling.LOCC.ProductOptimality

/-!
# Physical assembly of the finite-control protocol

Separate a finite-register estimate on the canonical purification from gate
simulation. The decoder acts on the entire control space, including any
leakage caused by the simulation. Its resource is reserved before the gate.
-/

open QIT Matrix Decoupling.LOCC
open scoped Matrix.Norms.L2Operator

namespace Decoupling.Achievability
noncomputable section

variable {a b x y r : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype x] [DecidableEq x] [Fintype y] [DecidableEq y] [Fintype r] [DecidableEq r]

/-- Sequential channels act sequentially also in the presence of a reference. -/
theorem id_prod_comp_map (Φ : Channel a b) (Ψ : Channel b x) (M : CMatrix (r × a)) :
    ((Channel.idChannel r).prod (Ψ.comp Φ)).map M =
      ((Channel.idChannel r).prod Ψ).map (((Channel.idChannel r).prod Φ).map M) :=
  by
    change MatrixMap.kron (Channel.idChannel r).map (Ψ.map.comp Φ.map) M =
      MatrixMap.kron (Channel.idChannel r).map Ψ.map
        (MatrixMap.kron (Channel.idChannel r).map Φ.map M)
    have he : (Channel.idChannel r).map.comp (Channel.idChannel r).map =
        (Channel.idChannel r).map := by
      ext X i j
      simp [Channel.idChannel, MatrixMap.ofKraus]
    rw [MatrixMap.kron_comp_apply_general, he]

/-- Ideal matrix before decoding, on a specified extension. -/
def controlledOutput (pre : Channel a x) (H : CMatrix x) (τ : State (r × a)) :
    CMatrix (r × x) :=
  let U := Matrix.kronecker (1 : CMatrix r) (NormedSpace.exp (Complex.I • H))
  U * (((Channel.idChannel r).prod pre).applyState τ).matrix * Uᴴ

/-- The same simulated gate works before every decoder, even if the control
has leaked outside the range of the quadrature isometry. -/
theorem simulated_error_le (ρ : State a) (τ : State (r × a)) (pre : Channel a x)
    (post : Channel x a) (G : Channel x x) (H : CMatrix x) (ε δ : ℝ)
    (hg : traceNorm ((((Channel.idChannel r).prod G).applyState
      (((Channel.idChannel r).prod pre).applyState τ)).matrix - controlledOutput pre H τ) ≤ ε)
    (hi : traceNorm (((Channel.idChannel r).prod post).map (controlledOutput pre H τ) -
      (τ.marginalA.prod ρ).matrix) ≤ δ) :
    extensionError (post.comp (G.comp pre)) ρ τ ≤ ε + δ := by
  let Z := controlledOutput pre H τ
  let L := (Channel.idChannel r).prod post
  let X := ((Channel.idChannel r).prod G).map (((Channel.idChannel r).prod pre).map τ.matrix)
  let T := (τ.marginalA.prod ρ).matrix
  change traceNorm (((Channel.idChannel r).prod (post.comp (G.comp pre))).map τ.matrix - T) ≤ _
  rw [id_prod_comp_map, id_prod_comp_map]
  change traceNorm (L.map X - T) ≤ _
  rw [← sub_add_sub_cancel (L.map X) (L.map Z) T]
  exact (traceNorm_add_le _ _).trans (add_le_add (by
    rw [← map_sub]
    exact (traceNorm_channel_map_le' L _).trans hg) hi)

/-- The finite problem after cutting large rotations. The only accuracy
condition concerns the ideal matrix. Gate simulation and budget rounding
are consequences, independent of the intermediate dimensions. -/
def FiniteControlEstimate (ρ : State (a × b)) (t : ℕ) (L δ : ℝ) : Prop :=
  ∃ (x y : Type) (_ : Fintype x) (_ : DecidableEq x) (_ : Fintype y) (_ : DecidableEq y)
    (pre : Channel (a × b) (x × y)) (post : Channel (x × y) (a × b))
    (D : ℕ) (u : Fin D → CMatrix x) (v : Fin D → CMatrix y)
    (w : Fin D → ℂ) (H : CMatrix (x × y)),
    BellRealizable 0 pre ∧ BellRealizable t post ∧
    (∀ j, u j ∈ Matrix.unitaryGroup x ℂ) ∧ (∀ j, v j ∈ Matrix.unitaryGroup y ℂ) ∧
    H = ∑ j, w j • Matrix.kronecker (u j) (v j) ∧ H.IsHermitian ∧ (∑ j, ‖w j‖) ≤ L ∧
    let τ := ρ.canonicalPurification.state
    traceNorm (((Channel.idChannel (a × b)).prod post).map (controlledOutput pre H τ) -
      (τ.marginalA.prod ρ).matrix) ≤ δ

/-- Uniform simulation, integer rounding and physical composition. -/
theorem finiteControl_protocol (L : ℝ) (T : ℕ) :
    ∃ K : ℕ, ∀ (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
      (ρ : State (a × b)) (h t : ℕ) (_ : 1 ≤ h) (_ : t ≤ T*h) (δ : ℝ),
      FiniteControlEstimate ρ t (L * h) δ →
      ∀ B : ℕ, K*h ≤ B →
        ∃ P : MultiRoundLOCC (a × BellHalf B) (b × BellHalf B) a b,
          P.maxBellCost ≤ B ∧ protocolError B P ρ ≤ Real.exp (-2 * h) + δ := by
  obtain ⟨C, hc, hs⟩ := simulation_by_LOCC_complex
  let J := ⌈C * (L + 2 / Real.log 2)⌉₊
  refine ⟨J + T, ?_⟩
  intro a b _ _ _ _ ρ h t hh ht δ hi B hb
  obtain ⟨x,y,fx,dx,fy,dy,pre,post,D,u,v,w,H,hpre,hpost,hu,hv,he,hH,hw,hδ⟩ := hi
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hε : Real.exp (-2 * h) < 1 / 2 := by
    rw [neg_mul, Real.exp_neg, ← one_div, one_div_lt_one_div (by positivity) (by norm_num)]
    linarith [Real.add_one_le_exp (2 * h)]
  obtain ⟨k,P,hk,hp,hg⟩ := hs x y D w u v hu hv H he hH _ (Real.exp_pos _) hε
  have hbudget : k ≤ J*h := by
    rw [Real.logb, one_div, Real.log_inv, Real.log_exp] at hk
    have hj : C * (L + 2 / Real.log 2) ≤ J := Nat.le_ceil _
    have hle : (k : ℝ) ≤ (J : ℝ) * h := by
      refine hk.trans ((mul_le_mul_of_nonneg_left (add_le_add_left hw _) hc.le).trans ?_)
      convert mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg h) using 1
      ring
    exact_mod_cast hle
  rw [Nat.add_mul] at hb
  obtain ⟨Q,hQ,hreal⟩ := ((hpre.thenChannel (BellRealizable.effective P hp)).thenChannel
    hpost).protocol (t := B) (by omega)
  refine ⟨Q,hQ,?_⟩
  rw [protocolError, hreal]
  exact simulated_error_le ρ ρ.canonicalPurification.state pre post _ H _ δ
    (hg _ (((Channel.idChannel _).prod pre).applyState ρ.canonicalPurification.state)) hδ

/-- Exact preparation at the endpoint, with a bound on every path. -/
theorem linear_exact_protocol (ρ : State (a × b)) (n K : ℕ)
    (hK : ceilLog2 (schmidtNumber (ρ.tensorPowerBipartite 1)) ≤ K) :
    ∃ P : MultiRoundLOCC (TensorPower a n × BellHalf (K*n))
      (TensorPower b n × BellHalf (K*n)) (TensorPower a n) (TensorPower b n),
      P.maxBellCost = 0 ∧ protocolError (K*n) P (ρ.tensorPowerBipartite n) = 0 := by
  have hd := schmidtNumber_tensorPowerBipartite_mul_le ρ 1 n
  rw [Nat.mul_one] at hd
  have hj := (le_two_pow_ceilLog2 (schmidtNumber (ρ.tensorPowerBipartite 1))).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) hK)
  have he := hd.trans (Nat.pow_le_pow_left hj n)
  rw [← pow_mul] at he
  obtain ⟨P,hp,hE⟩ := exists_compressedTeleportationProtocol_zeroCost _ _ he
  exact ⟨P,hp,protocolError_eq_zero_of_effectiveChannel_eq_replacer _ _ _ hE⟩

/-- The nontrivial range alone suffices. Below the square-root scale the
identity tree suffices, and the endpoint uses exact preparation. -/
theorem eqFree_of_finiteControl (ρ : State (a × b)) (L : ℝ) (T : ℕ) {C c : ℝ}
    (hC : 0 < C) (hc : 0 < c)
    (hi : ∀ n h : ℕ, 1 ≤ h → h < n → n < h^2 → ∃ t ≤ T*h,
      FiniteControlEstimate (ρ.tensorPowerBipartite n) t (L*h)
        (C * Real.exp (-c * (h : ℝ)^2 / n))) : eqFree ρ := by
  obtain ⟨J,hs⟩ := finiteControl_protocol L T
  let K := max J (ceilLog2 (schmidtNumber (ρ.tensorPowerBipartite 1)))
  let d := min c 2
  have hd : 0 < d := lt_min hc (by norm_num)
  refine ⟨K,max (1+C) (2*Real.exp d),d,by positivity,hd,?_⟩
  intro n h hh hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hh' : (h : ℝ) ≤ n := by exact_mod_cast hn
  rcases hn.eq_or_lt with he|hlt
  · subst h
    obtain ⟨P,_,he⟩ := linear_exact_protocol ρ n K (le_max_right _ _)
    exact ⟨P,he.le.trans (by positivity)⟩
  by_cases hsq : n < h^2
  · obtain ⟨t,ht,hf⟩ := hi n h hh hlt hsq
    obtain ⟨P,_,hp⟩ := hs _ _ _ h t hh ht _ hf (K*h) (Nat.mul_le_mul_right h (le_max_left _ _))
    let E := Real.exp (-d * (h : ℝ)^2 / n)
    have h1 : Real.exp (-2 * h) ≤ E := by
      apply Real.exp_le_exp.mpr
      apply (le_div_iff₀ hn').mpr
      have h2 : d ≤ 2 := min_le_right _ _
      nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (h : ℝ)),
        mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg h)]
    have h2 : Real.exp (-c * (h : ℝ)^2 / n) ≤ E :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (sq_nonneg _)) hn'.le)
    refine ⟨P,hp.trans ?_⟩
    apply (add_le_add h1 (mul_le_mul_of_nonneg_left h2 hC.le)).trans
    rw [← one_add_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have hle : (h : ℝ)^2 ≤ n := by exact_mod_cast le_of_not_gt hsq
    refine ⟨identityProtocol _,(protocolError_le_two _ _ _).trans ?_⟩
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    rw [mul_assoc, ← Real.exp_add]
    apply le_mul_of_one_le_right (by norm_num)
    rw [Real.one_le_exp_iff, add_comm, ← neg_le_iff_add_nonneg, le_div_iff₀ hn']
    exact mul_le_mul_of_nonpos_left hle (neg_nonpos.mpr hd.le)

end
end Decoupling.Achievability
