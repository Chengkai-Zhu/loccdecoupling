import Decoupling.Achievability.UniversalReduction
import Decoupling.Achievability.TailDecomposition
import Decoupling.Achievability.TailWeights

/-!
# Remaining representation-theoretic input to universal achievability

For each irreducible summand in the failure space one needs a state
with a negative last weight, the stated lower support bound and the
directional first moment. Decomposition, Schur averaging and the rest
of the protocol are consequences of this input.
-/

open QIT Matrix Decoupling.Representation Decoupling.LOCC
open scoped ComplexOrder MatrixOrder

namespace Decoupling.Achievability
noncomputable section

/-- The remaining statement is local to a single bad irreducible block. -/
def BadBlockWeights {r : ℕ} (hr : 2 ≤ r) (s h : ℕ) (D : Mat r) (C : PolarControl r) : Prop :=
  ∀ P : CMatrix (EIndex r (s+h) s D C), 0 ≤ P → P * P = P → P ≠ 0 →
    (1 - occupiedProjection s h D C) * P = P →
    (∀ U, Commute P (occupiedShift s h D C U).1) →
    OrbitIrreducible (fun U => (occupiedShift s h D C U).1) P →
    ∃ σ : State (EIndex r (s+h) s D C), P * σ.matrix = σ.matrix ∧
      Nonempty (OccupiedWeightData hr s h D C σ)

/-- No assumptions on the number of summands or their dimensions. -/
theorem hasTailBlocks_of_weights {r : ℕ} (hr : 2 ≤ r) (σ : State (Fin r)) (C : PolarControl r)
    (hw : ∀ s h : ℕ, 1 ≤ s → 1 ≤ h → s+h < h^2 →
      BadBlockWeights hr s h (psdSqrt σ.matrix) C) : HasTailBlocks hr σ C := by
  intro s h hs hh hsq
  have he := occupiedTailBlocks_nonempty hr s h (psdSqrt σ.matrix) C
    (stateLeastEigenvalue σ (by omega)/2)
  obtain ⟨m,hm⟩ := he (by
    intro P hp hi hn hf hc hir
    obtain ⟨ξ,hξ,⟨B⟩⟩ := hw s h hs hh hsq P hp hi hn hf hc hir
    exact ⟨ξ,hξ,B.witness,B.witness_eq⟩)
  exact ⟨Fin m,inferInstance,hm⟩

/-- The only hypothesis beyond the physical input is the weight statement
on each nonzero bad irreducible summand for the selected polar control. -/
theorem eqFree_of_badBlockWeights {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : State (a × b))
    (hw : ∀ (r : ℕ) (hr : 2 ≤ r) (σ : State (Fin r)), 0 < stateLeastEigenvalue σ (by omega) →
      ∃ C : PolarControl r, ∀ s h : ℕ, 1 ≤ s → 1 ≤ h → s+h < h^2 →
        BadBlockWeights hr s h (psdSqrt σ.matrix) C) : eqFree ρ := by
  apply eqFree_of_tailBlocks ρ
  intro r hr σ hp
  obtain ⟨C,hC⟩ := hw r hr σ hp
  exact ⟨C,hasTailBlocks_of_weights hr σ C hC⟩

end
end Decoupling.Achievability
