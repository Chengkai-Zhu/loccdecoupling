import Decoupling.LOCC.PureStateMajorization

/-!
# Regression examples for deterministic pure-state majorization

These examples exercise the principal interfaces of
`Decoupling.LOCC.PureStateMajorization`:

* the canonical one-way protocol on maximally entangled and product
  Schmidt vectors;
* equalities and boundary values of Schmidt prefixes for general states,
  including unequal local dimensions;
* the general necessity theorem specialized to unequal local dimensions.
-/

open scoped BigOperators

open QIT

namespace Decoupling.LOCC

noncomputable section

/-- Uniform two-level Schmidt vector, representing a maximally entangled
two-qubit pair. -/
def exampleUniformVec : Fin 2 → ℝ := fun _ => (1 / 2 : ℝ)

/-- Point-mass two-level Schmidt vector, representing a product state. -/
def exampleProductVec : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0

lemma exampleUniformVec_nonneg : ∀ i, 0 ≤ exampleUniformVec i := by
  intro i
  norm_num [exampleUniformVec]

lemma exampleProductVec_nonneg : ∀ i, 0 ≤ exampleProductVec i := by
  intro i
  fin_cases i <;> norm_num [exampleProductVec]

/-- A non-diagonal two-qubit pure state (the swap-paired Bell state). -/
def exampleNonDiagonalState : PureVector (Prod (Fin 2) (Fin 2)) :=
  PureVector.maximallyEntangled (Equiv.swap (0 : Fin 2) 1)

lemma exampleSchmidtMajorizedBy_refl :
    ∀ {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
      (ψ : PureVector (Prod a b)), SchmidtMajorizedBy ψ ψ := by
  intro a b _ _ _ _ ψ k
  exact le_rfl

/-- The canonical protocol realizes the maximally entangled (uniform) Schmidt
vector via an explicit finite one-way LOCC tree. -/
theorem example_canonical_maximallyEntangled_protocol :
    ∃ (w : Equiv.Perm (Fin 2) → ℝ)
      (P : MultiRoundLOCC (Fin 2) (Fin 2) (Fin 2) (Fin 2)),
      (∀ π, 0 ≤ w π) ∧ (∑ π, w π = 1) ∧
        P.realization.map (rankOneMatrix (diagAmp exampleUniformVec)) =
          rankOneMatrix (diagAmp exampleUniformVec) := by
  obtain ⟨w, P, hw0, hw1, hP⟩ :=
    exists_canonicalProtocol_of_majorizes (N := 2) (lam := exampleUniformVec)
      (mu := exampleUniformVec) (0 : Fin 2) exampleUniformVec_nonneg
      exampleUniformVec_nonneg (QIT.majorizes_refl exampleUniformVec)
  exact ⟨w, P, hw0, hw1, hP⟩

/-- The canonical protocol realizes the product-state Schmidt vector via an
explicit finite one-way LOCC tree. -/
theorem example_canonical_product_protocol :
    ∃ (w : Equiv.Perm (Fin 2) → ℝ)
      (P : MultiRoundLOCC (Fin 2) (Fin 2) (Fin 2) (Fin 2)),
      (∀ π, 0 ≤ w π) ∧ (∑ π, w π = 1) ∧
        P.realization.map (rankOneMatrix (diagAmp exampleProductVec)) =
          rankOneMatrix (diagAmp exampleProductVec) := by
  obtain ⟨w, P, hw0, hw1, hP⟩ :=
    exists_canonicalProtocol_of_majorizes (N := 2) (lam := exampleProductVec)
      (mu := exampleProductVec) (0 : Fin 2) exampleProductVec_nonneg
      exampleProductVec_nonneg (QIT.majorizes_refl exampleProductVec)
  exact ⟨w, P, hw0, hw1, hP⟩

/-- Boundary values of Schmidt prefixes on an unequal-dimensional input
`Fin 2 ⊗ Fin 3`. -/
example (ψ : PureVector (Prod (Fin 2) (Fin 3))) :
    schmidtPrefix ψ 0 = 0 ∧ schmidtPrefix ψ 3 = 1 ∧ schmidtTotal ψ = 1 := by
  refine ⟨schmidtPrefix_zero ψ, ?_, schmidtTotal_eq_one ψ⟩
  apply schmidtPrefix_eq_one_of_card_le
  simp

/-- Necessity of Schmidt majorization across unequal local dimensions
`Fin 2 ⊗ Fin 3 → Fin 3 ⊗ Fin 2`. -/
example (ψ : PureVector (Prod (Fin 2) (Fin 3)))
    (φ : PureVector (Prod (Fin 3) (Fin 2)))
    (P : MultiRoundLOCC (Fin 2) (Fin 3) (Fin 3) (Fin 2))
    (h : P.realization.applyState ψ.state = φ.state) :
    SchmidtMajorizedBy ψ φ :=
  MultiRoundLOCC.schmidtMajorizedBy_of_applyState P ψ φ h

/-- Failing majorization regression: converting a product state (point-mass
Schmidt vector) into a maximally entangled pair (uniform vector) is not
allowed by the majorization order. -/
example : ¬ QIT.Majorizes exampleUniformVec exampleProductVec := by
  intro h
  have huni : Antitone exampleUniformVec := by
    intro i j hij
    simp [exampleUniformVec]
  have hprod : Antitone exampleProductVec := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [exampleProductVec]
  have hp := h.1 1
  rw [descPrefixSum_eq_vecPrefix_fin hprod 1,
      descPrefixSum_eq_vecPrefix_fin huni 1] at hp
  simp [exampleUniformVec, exampleProductVec] at hp
  norm_num at hp

/-- The average output prefix of any protocol is bounded below by the input
prefix, for a product-shaped unequal-dimensional instance. -/
example (ψ : PureVector (Prod (Fin 2) (Fin 3)))
    (P : MultiRoundLOCC (Fin 2) (Fin 3) (Fin 3) (Fin 2)) (k : ℕ) :
    schmidtPrefix ψ k ≤ P.averagePrefix ψ k :=
  MultiRoundLOCC.averagePrefix_ge P ψ k

/-- General-state sufficiency for a concrete non-diagonal two-qubit state:
the swap Bell state can be converted to itself by a zero-Bell-cost finite
adaptive LOCC protocol. -/
example :
    ∃ P : MultiRoundLOCC (Fin 2) (Fin 2) (Fin 2) (Fin 2),
      P.maxBellCost = 0 ∧
        P.realization.applyState exampleNonDiagonalState.state =
          exampleNonDiagonalState.state :=
  (nielsen_pureStateMajorization_iff exampleNonDiagonalState exampleNonDiagonalState).mpr
    (exampleSchmidtMajorizedBy_refl exampleNonDiagonalState)

/-- Full Nielsen iff for arbitrary pure states across unequal local dimensions
`Fin 2 ⊗ Fin 3 → Fin 3 ⊗ Fin 2`. -/
example (ψ : PureVector (Prod (Fin 2) (Fin 3)))
    (φ : PureVector (Prod (Fin 3) (Fin 2))) :
    (∃ P : MultiRoundLOCC (Fin 2) (Fin 3) (Fin 3) (Fin 2),
        P.maxBellCost = 0 ∧ P.realization.applyState ψ.state = φ.state) ↔
      SchmidtMajorizedBy ψ φ :=
  nielsen_pureStateMajorization_iff ψ φ

/-- General-state sufficiency schema for arbitrary unequal-dimensional input
and output pure states. -/
example (ψ : PureVector (Prod (Fin 2) (Fin 3)))
    (φ : PureVector (Prod (Fin 3) (Fin 2)))
    (h : SchmidtMajorizedBy ψ φ) :
    ∃ P : MultiRoundLOCC (Fin 2) (Fin 3) (Fin 3) (Fin 2),
      P.maxBellCost = 0 ∧ P.realization.applyState ψ.state = φ.state :=
  (nielsen_pureStateMajorization_iff ψ φ).mpr h

end

end Decoupling.LOCC
