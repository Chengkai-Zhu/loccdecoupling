import Decoupling.LOCC.ConversionShuffle

open QIT Decoupling.Converse
namespace Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

example (ρ : State (a × b)) (q : ℕ) :
    ∃ τ, ConversionStep 0 0 (ρ.tensorPowerBipartite q) τ ∧ τ = ρ.tensorPowerBipartite q := by
  obtain ⟨τ, ht, he⟩ := exists_conversionShuffle (ρ.tensorPowerBipartite q)
  refine ⟨τ, ht, State.ext ?_⟩
  simp only [tensorPowerBipartite_reindex_permEquiv, ← Finset.sum_smul] at he
  have hs : (∑ _ : Equiv.Perm (Fin q), (uniformPermScalar q : ℂ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, uniformPermScalar,
      Complex.ofReal_inv, Complex.ofReal_natCast]
    exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)
  rwa [hs, one_smul] at he

#print axioms exists_conversionLocalMix
#print axioms exists_conversionShuffle

end Decoupling.LOCC
