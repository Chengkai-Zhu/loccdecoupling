import Decoupling.LOCC.ExactInfimumComponent

open QIT
open scoped MatrixOrder ComplexOrder
namespace Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

example (σ : State (a × b)) (hs : schmidtNumber σ = 1) (n : ℕ) :
    schmidtNumber (σ.tensorPowerBipartite n) = 1 := by
  apply le_antisymm _ (one_le_schmidtNumber _)
  simpa [hs] using schmidtNumber_tensorPowerBipartite_le_pow σ n

example (ρ : State (a × b)) (h : HasProductVectorInSupport ρ) :
    ∃ (σ : State (a × b)) (w : ℝ), 0 < w ∧ schmidtNumber σ = 1 ∧
      ∀ n, ((w ^ n : ℝ) : ℂ) • (σ.tensorPowerBipartite n).matrix ≤
        (ρ.tensorPowerBipartite n).matrix := by
  obtain ⟨σ, w, hw, hs, hle⟩ := exists_weighted_schmidtNumber_one ρ h
  exact ⟨σ, w, hw, hs, weighted_tensorPowerBipartite_le hw.le hle⟩

#print axioms exists_weighted_schmidtNumber_one
#print axioms weighted_tensorPowerBipartite_le
#print axioms schmidtNumber_tensorPowerBipartite_le_pow

end Decoupling.LOCC
