import Decoupling.Flagged.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Order.Compact

open scoped BigOperators

namespace Decoupling.Flagged

noncomputable section

theorem probabilitySimplex_eq_range (n : ℕ) :
    ProbabilitySimplex n =
      Set.range (fun t : Convexity.StdSimplex ℝ (Fin (n + 1)) =>
        (t.weights : Fin (n + 1) → ℝ)) := by
  rw [Convexity.StdSimplex.range_toFun_comp_weights]
  ext q
  simp [ProbabilitySimplex]

theorem isCompact_probabilitySimplex (n : ℕ) : IsCompact (ProbabilitySimplex n) := by
  rw [probabilitySimplex_eq_range, ← Set.image_univ]
  exact isCompact_univ.image
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).continuous

theorem continuous_conditionalScore (n : ℕ) (p : ℝ) (b : ℕ) (j : Fin (n + 1)) :
    Continuous (fun q => conditionalScore n p b j q) := by
  unfold conditionalScore
  fun_prop

theorem exists_conditionalScore_eq_conditionalOptimum
    (n : ℕ) (p : ℝ) (b : ℕ) (j : Fin (n + 1)) :
    ∃ q ∈ ProbabilitySimplex n,
      conditionalScore n p b j q = conditionalOptimum n p b j := by
  obtain ⟨q, hq, hmax⟩ := (isCompact_probabilitySimplex n).exists_isMaxOn
    ⟨pointMass n j, pointMass_mem_simplex n j⟩
    (continuous_conditionalScore n p b j).continuousOn
  refine ⟨q, hq, le_antisymm (le_conditionalOptimum n p b j hq) ?_⟩
  exact conditionalOptimum_le n p b j (fun r hr => hmax hr)

theorem conditionalOptimum_mem_scoreSet (n : ℕ) (p : ℝ) (b : ℕ) (j : Fin (n + 1)) :
    conditionalOptimum n p b j ∈ scoreSet n p b j := by
  obtain ⟨q, hq, hscore⟩ := exists_conditionalScore_eq_conditionalOptimum n p b j
  exact ⟨q, hq, hscore.symm⟩

theorem isGreatest_conditionalOptimum (n : ℕ) (p : ℝ) (b : ℕ) (j : Fin (n + 1)) :
    IsGreatest (scoreSet n p b j) (conditionalOptimum n p b j) := by
  refine ⟨conditionalOptimum_mem_scoreSet n p b j, ?_⟩
  intro x hx
  exact le_csSup (scoreSet_bddAbove n p b j) hx

end

end Decoupling.Flagged
