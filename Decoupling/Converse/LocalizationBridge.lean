import Decoupling.Converse.Blurring
import Decoupling.Converse.LocalizationCost
import Decoupling.Converse.LocalizationIteration
import Decoupling.Converse.LocalizationDefect

/-!
# From a single comparison channel to the fixed-tolerance estimate

A commuting family picks out the chosen purification. Uhlmann's theorem
lifts the nearby state to the same reference. Filtering the latter and then
discarding the reference only requires a comparison on one degree at a time.
-/

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open QIT Matrix

namespace Decoupling.Converse.LocalizationPolynomial
noncomputable section

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

theorem repeated_separable (Ψ : Channel (a × b) (a × b))
    (h : ∀ σ, IsSeparable σ → IsSeparable (Ψ.applyState σ)) (k : ℕ)
    (σ : State (a × b)) (hσ : IsSeparable σ) :
    IsSeparable ((repeated Ψ k).applyState σ) := by
  induction k with
  | zero => rwa [repeated, State.idChannel_applyState]
  | succ k ih =>
    rw [repeated, Channel.applyState_comp]
    exact h _ ih

variable {X : Type} [Fintype X] [DecidableEq X]

private theorem normalized_comparison {Φ : Channel X (a × b)}
    {Ψ : Channel (a × b) (a × b)} {A : CMatrix X} {R t : ℝ}
    (hs : StepBound Φ Ψ A R) (hr : 1 ≤ R) (σ : State X) (k : ℕ) (ht : 1 ≤ t) :
    Φ.map ((t⁻¹ • op A k) * σ.matrix * (t⁻¹ • op A k)ᴴ) ≤
      ((10 * R)^k) • ((repeated Ψ k).applyState (Φ.applyState σ)).matrix := by
  have h := op_domination hs hr σ k
  have hpos := (Φ.mapsPositive _ (σ.pos.mul_mul_conjTranspose_same (op A k))).nonneg
  rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
  have h1 := inv_le_one_of_one_le₀ ht
  have h0 := inv_nonneg.mpr (zero_le_one.trans ht)
  rw [smul_smul]
  have he := smul_le_smul_of_nonneg_right ((mul_le_of_le_one_right h0 h1).trans h1) hpos
  rw [one_smul] at he
  exact he.trans h

/-- A fixed comparison for the shifted average gives the required defect
estimate for every nearby input state, with one channel iterate per degree. -/
theorem localized_blurring {n k : ℕ} (hn : 1 ≤ n)
    (α ξ : State (a × b)) (θ : PureVector ((a × b) × (a × b))) (hθ : θ.Purifies α)
    (p : Fin n → CMatrix ((a × b) × (a × b)))
    (hh : ∀ i, (p i).IsHermitian) (hi : ∀ i, p i * p i = p i)
    (hc : ∀ i j, Commute (p i) (p j)) (hp : projectionIntersection p hc = θ.state.matrix)
    (Ψ : Channel (a × b) (a × b)) {R η L : ℝ} (hr : 1 ≤ R)
    (hs : StepBound (Channel.traceOutLeft (a × b) (a × b)) Ψ
      (projectionAverage p + (n : ℝ)⁻¹ • 1) R)
    (hη : 0 < η) (hη1 : η ≤ 1) (hd : ξ.purifiedDistance α ≤ Real.sqrt (1 - η))
    (hf : 1 ≤ f k (1 + 1 / (n : ℝ))) (hε : 1 ≤ η * f k (1 + 1 / (n : ℝ)))
    (hL : (2 / η) * (10 * R)^k ≤ L) :
    ((α.matrix - L • ((repeated Ψ k).applyState ξ).matrix)⁺).trace.re ≤ 2 * η := by
  let Φ := Channel.traceOutLeft (a × b) (a × b)
  let A := projectionAverage p + (n : ℝ)⁻¹ • (1 : CMatrix ((a × b) × (a × b)))
  let t := f k (1 + 1 / (n : ℝ))
  let K := t⁻¹ • op A k
  obtain ⟨ψ, hψ, ho⟩ := PureVector.exists_purification_with_overlapSq_eq_squaredFidelity
    (σ := ξ) hθ le_rfl
  have hov : η ≤ θ.overlapSq ψ := by
    rw [ho]
    rw [State.purifiedDistance_comm, State.purifiedDistance_eq] at hd
    have h := (Real.sqrt_le_sqrt_iff (sub_nonneg.mpr hη1)).mp hd
    linarith
  have hk : ‖K - θ.state.matrix‖ ≤ η := by
    rw [← hp]
    exact op_close_intersection hn p hh hi hc hf hε
  have hdef := channel_localization_defect Φ θ ψ K hη hov hk
  have he : Φ.applyState θ.state = α := State.ext hθ
  have he' : Φ.applyState ψ.state = ξ := State.ext hψ
  rw [he, show 2 * η ^ 2 / η = 2 * η by field_simp] at hdef
  have hdirect := normalized_comparison hs hr ψ.state k hf
  change Φ.map (K * ψ.state.matrix * Kᴴ) ≤
    ((10 * R)^k) • ((repeated Ψ k).applyState (Φ.applyState ψ.state)).matrix at hdirect
  rw [he'] at hdirect
  have hw := Φ.mapsPositive _ (ψ.state.pos.mul_mul_conjTranspose_same K)
  apply le_trans _ hdef
  apply trace_posPart_mono
    (α.pos.isHermitian.sub (((repeated Ψ k).applyState ξ).pos.isHermitian.smul (star_trivial _)))
    (α.pos.isHermitian.sub (hw.isHermitian.smul (star_trivial _)))
  apply sub_le_sub_left
  apply (smul_le_smul_of_nonneg_left hdirect (show 0 ≤ 2 / η by positivity)).trans
  rw [smul_smul]
  exact smul_le_smul_of_nonneg_right hL ((repeated Ψ k).applyState ξ).pos.nonneg

end
end Decoupling.Converse.LocalizationPolynomial
