import Decoupling.Information.PrescribedComponent

open scoped BigOperators ComplexOrder MatrixOrder Topology

open Filter QIT

namespace Decoupling.Information

noncomputable section

/-- A diagonal (hence commuting) qubit state on `Bool`. -/
def boolDiagState (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : State Bool where
  matrix := Matrix.diagonal
    (fun i : Bool => if i = true then (p : ℂ) else ((1 - p : ℝ) : ℂ))
  pos := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    cases i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact_mod_cast sub_nonneg.mpr hp1
    · simp only [↓reduceIte]
      exact_mod_cast hp0
  trace_eq_one := by
    rw [Matrix.trace_diagonal]
    simp [Complex.ofReal_sub]

example {a : Type} [Fintype a] [DecidableEq a] (ρ : State a) :
    ρ.relativeEntropy ρ = (0 : EReal) := by
  exact relativeEntropy_self ρ

example {a : Type} [Fintype a] [DecidableEq a] (ξ ρ : State a)
    (hSupp : Matrix.Supports ξ.matrix ρ.matrix) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => traceNorm
      (prescribedComponentFin ξ ρ δ n - entryTensorPow ξ.matrix n)) atTop (𝓝 0) := by
  exact tendsto_traceNorm_prescribedComponentFin_sub ξ ρ hSupp hδ

example {a : Type} [Fintype a] [DecidableEq a] (ξ ρ : State a)
    (hSupp : Matrix.Supports ξ.matrix ρ.matrix) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => traceNorm
      (prescribedComponent ξ ρ δ n - (ξ.tensorPower n).matrix)) atTop (𝓝 0) := by
  exact tendsto_traceNorm_prescribedComponent_sub ξ ρ hSupp hδ

example {a : Type} [Fintype a] [DecidableEq a] (ξ ρ : State a) (δ : ℝ) (n : ℕ) :
    (prescribedComponent ξ ρ δ n).PosSemidef ∧
      (prescribedComponent ξ ρ δ n).trace.re ≤ 1 := by
  exact ⟨prescribedComponent_posSemidef ξ ρ δ n,
    prescribedComponent_trace_re_le_one ξ ρ δ n⟩

/-- A commuting-state regression: diagonal qubit states with rate `1` and `D = 0`. -/
example (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ T : ∀ n : ℕ, CMatrix (TensorPower Bool n),
      (∀ n, (T n).PosSemidef) ∧
      (∀ n, (T n) ≤ (((2 : ℝ) ^ ((n : ℝ) * (1 : ℝ)) : ℝ) : ℂ) •
        ((boolDiagState p hp0 hp1).tensorPower n).matrix) ∧
      (∀ n, (T n).trace.re ≤ 1) ∧
      Tendsto (fun n : ℕ => traceNorm
        (T n - ((boolDiagState p hp0 hp1).tensorPower n).matrix)) atTop (𝓝 0) := by
  refine exists_prescribedComponent_sequence (boolDiagState p hp0 hp1)
    (boolDiagState p hp0 hp1) (D := 0) ?_ (rate := 1) (by norm_num)
  exact relativeEntropy_self _

/-- A product-state regression: any product target state with rate `1` and `D = 0`. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ₁ : State a) (ρ₂ : State b) :
    ∃ T : ∀ n : ℕ, CMatrix (TensorPower (Prod a b) n),
      (∀ n, (T n).PosSemidef) ∧
      (∀ n, (T n) ≤ (((2 : ℝ) ^ ((n : ℝ) * (1 : ℝ)) : ℝ) : ℂ) •
        ((ρ₁.prod ρ₂).tensorPower n).matrix) ∧
      (∀ n, (T n).trace.re ≤ 1) ∧
      Tendsto (fun n : ℕ => traceNorm
        (T n - ((ρ₁.prod ρ₂).tensorPower n).matrix)) atTop (𝓝 0) := by
  refine exists_prescribedComponent_sequence (ρ₁.prod ρ₂) (ρ₁.prod ρ₂)
    (D := 0) ?_ (rate := 1) (by norm_num)
  exact relativeEntropy_self _

/-- Finite-product normalization regression. -/
example (n : ℕ) :
    (∑ x : Fin n → Bool,
      seqWeight (fun i : Bool => if i = true then (1 / 2 : ℝ) else (1 / 2 : ℝ)) n x) = 1 := by
  exact sum_seqWeight (w := fun i : Bool => if i = true then (1 / 2 : ℝ) else (1 / 2 : ℝ))
    (by simp) n

example (i : Bool) (n : ℕ) :
    0 ≤ seqWeight (fun b : Bool => if b = true then (1 / 2 : ℝ) else (1 / 2 : ℝ)) n
      (fun _ => i) := by
  exact seqWeight_nonneg (fun _ => by norm_num) n _

example (i : Bool) (_n : ℕ) :
    0 ≤ spectralOverlapWeight (boolDiagState (1 / 2) (by norm_num) (by norm_num))
      (boolDiagState (1 / 2) (by norm_num) (by norm_num)) i := by
  exact spectralOverlapWeight_nonneg _ _ i

end

end Decoupling.Information
