import QIT.Information.Entropy.StrongSubadditivity

/-!
# A cross-cut entropy bound from strong subadditivity

On a pure state of X R X' R', apply strong subadditivity to X' X R.
The complementary marginal R' has the entropy of X' X R. Equality of the
two reference entropies then gives the bound on I(X:R).
-/

open QIT

namespace Decoupling.Representation

variable {X R : Type*} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]

/-- An extension with equal reference entropies bounds mutual information by the
entropy across the cut separating both copies of X from both references. -/
theorem shuffle_mutual_le_cross (ψ : PureVector ((X × R) × (X × R)))
    (hs : ψ.state.marginalA.marginalB.vonNeumann = ψ.state.marginalB.marginalB.vonNeumann) :
    mutualInformation ψ.state.marginalA ≤
      (ψ.state.reindex (Equiv.prodProdProdComm X R X R)).marginalA.vonNeumann := by
  let e : ((X × R) × (X × R)) ≃ (((X × X) × R) × R) :=
    { toFun := fun p ↦ (((p.2.1, p.1.1), p.1.2), p.2.2)
      invFun := fun p ↦ ((p.1.1.2, p.1.2), (p.1.1.1, p.2))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let ω := (ψ.reindex e).state
  have hXR : ω.marginalA.marginalBC = ψ.state.marginalA := by
    apply State.ext
    ext i j
    simp [ω, e, PureVector.reindex_state, State.reindex, State.marginalA, State.marginalBC,
      partialTraceB, Fintype.sum_prod_type]
  have hXX : ω.marginalA.marginalAB =
      (ψ.state.reindex (Equiv.prodProdProdComm X R X R)).marginalA.reindex
        (Equiv.prodComm X X) := by
    apply State.ext
    ext i j
    simp [ω, e, PureVector.reindex_state, State.reindex, State.marginalAB, State.marginalA,
      partialTraceB, Fintype.sum_prod_type, Equiv.prodProdProdComm, Equiv.prodComm]
  have hR : ω.marginalB = ψ.state.marginalB.marginalB := by
    apply State.ext
    ext i j
    simp [ω, e, PureVector.reindex_state, State.reindex, State.marginalB,
      partialTraceA, Fintype.sum_prod_type]
  have hdual : ω.marginalA.vonNeumann = ω.marginalB.vonNeumann :=
    State.pureVector_marginalA_vonNeumann_eq_marginalB (ψ.reindex e)
  have hssa := State.condMutualInfo_nonneg ω.marginalA
  rw [State.condMutualInfo_eq, ← State.marginalBC_marginalA_eq_marginalBOfABC,
    hXR, hXX, State.vonNeumann_reindex, hdual, hR, ← hs] at hssa
  unfold mutualInformation
  linarith only [hssa]

end Decoupling.Representation
