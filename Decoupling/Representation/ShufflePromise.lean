/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Decoupling.Representation.ShuffleSupport
import Decoupling.Achievability.FiniteInputSupport

/-!
# The support promise for the physical shuffle

A marginal supported on the physical embedding determines an extension on
the word space with the same reference marginal. The reference stays in the
last register throughout the statement.
-/

open QIT QIT.TensorPower Matrix Decoupling.Achievability Decoupling.LOCC

namespace Decoupling.Representation

variable {r : ℕ} {A B R : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype R] [DecidableEq R]

/-- Compress a supported physical input, preserving both the given word marginal
and the reference marginal. The word marginal can be correlated across sites. -/
theorem exists_physicalSupport_compression (n : ℕ) (E : Matrix (A × B) (Fin r) ℂ)
    (hE : Eᴴ * E = 1) (D : CMatrix (Fin n → Fin r))
    (ρ : State ((TensorPower A n × TensorPower B n) × R))
    (hρ : ρ.marginalA.matrix = physicalSupport n E * D * (physicalSupport n E)ᴴ) :
    ∃ τ : State ((Fin n → Fin r) × R), τ.marginalA.matrix = D ∧
      τ.marginalB = ρ.marginalB ∧
      ρ.matrix = Matrix.kronecker (physicalSupport n E) (1 : CMatrix R) * τ.matrix *
        (Matrix.kronecker (physicalSupport n E) (1 : CMatrix R))ᴴ := by
  let S := ρ.reindex (Equiv.prodComm _ R)
  obtain ⟨τ, hτ, hr, he⟩ := exists_input_compression S (physicalSupport n E)
    (physicalSupport_isometry n E hE) D hρ
  refine ⟨τ, hτ, hr, ?_⟩
  ext i j
  have h := congrFun (congrFun he (Prod.swap i)) (Prod.swap j)
  rw [present, reindex_map_apply] at h
  exact h

/-- The physical support promise for a tensor power of a compressed state. -/
theorem exists_physicalSupport_extension (n : ℕ) (E : Matrix (A × B) (Fin r) ℂ)
    (hE : Eᴴ * E = 1) (σ : State (Fin r))
    (ρ : State ((TensorPower A n × TensorPower B n) × R))
    (hρ : ρ.marginalA.matrix =
      physicalSupport n E * tensorPowMatrixPi σ.matrix n * (physicalSupport n E)ᴴ) :
    ∃ τ : State ((Fin n → Fin r) × R),
      ρ.matrix = Matrix.kronecker (physicalSupport n E) (1 : CMatrix R) * τ.matrix *
        (Matrix.kronecker (physicalSupport n E) (1 : CMatrix R))ᴴ := by
  obtain ⟨τ, _, _, he⟩ := exists_physicalSupport_compression n E hE _ ρ hρ
  exact ⟨τ, he⟩

/-- Apply the promise directly to the project's bipartite tensor-power convention. -/
theorem exists_physicalSupport_iid (n : ℕ) (E : Matrix (A × B) (Fin r) ℂ)
    (hE : Eᴴ * E = 1) (M : CMatrix (Fin r)) (ω : State (A × B))
    (hω : E * M * Eᴴ = ω.matrix)
    (ρ : State ((TensorPower A n × TensorPower B n) × R))
    (hρ : ρ.marginalA = ω.tensorPowerBipartite n) :
    ∃ τ : State ((Fin n → Fin r) × R), τ.marginalA.matrix = tensorPowMatrixPi M n ∧
      τ.marginalB = ρ.marginalB ∧
      ρ.matrix = Matrix.kronecker (physicalSupport n E) (1 : CMatrix R) * τ.matrix *
        (Matrix.kronecker (physicalSupport n E) (1 : CMatrix R))ᴴ :=
  exists_physicalSupport_compression n E hE _ ρ
    ((congrArg State.matrix hρ).trans (physicalSupport_target n E ω M hω).symm)

end Decoupling.Representation
