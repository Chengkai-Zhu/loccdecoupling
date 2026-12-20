import Decoupling.Representation.ShuffleInformationPhysical
import Decoupling.Representation.JointCommutant
import Decoupling.Achievability.Decode
import Decoupling.Achievability.OneDirection

open QIT QIT.TensorPower Matrix

namespace Decoupling.Representation

theorem physicalShuffle_mutualInformation_le_contract {A B R : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R]
    (n : ℕ) (ω : State (A × B)) (ρ : State ((TensorPower A n × TensorPower B n) × R))
    (hρ : ρ.marginalA = ω.tensorPowerBipartite n) :
    mutualInformation (physicalShuffledState n ρ) ≤
      Real.logb 2 (Fintype.card (BoundedYoungDiagram ω.matrix.rank n) : ℝ) +
        2 * (⨆ Y : BoundedYoungDiagram ω.matrix.rank n,
          Real.logb 2 (Module.finrank ℂ (DiagramMultiplicity Y) : ℝ)) :=
  physicalShuffle_mutualInformation_le n ω ρ hρ

theorem physicalShuffle_mutualInformation_le_log_contract {A B R : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R]
    (n : ℕ) (ω : State (A × B)) (ρ : State ((TensorPower A n × TensorPower B n) × R))
    (hρ : ρ.marginalA = ω.tensorPowerBipartite n) :
    mutualInformation (physicalShuffledState n ρ) ≤
      ((ω.matrix.rank : ℝ) ^ 2 - 1) * Real.logb 2 ((n : ℝ) + 1) :=
  physicalShuffle_mutualInformation_le_log n ω ρ hρ

theorem jointCommutant_iff_contract {r n : ℕ} {A : CMatrix (Fin n → Fin r)} :
    A ∈ unitaryCommutant r n ∧ A ∈ permutationCommutant (Fin r) n ↔
      ∃! c : BoundedYoungDiagram r n → ℂ, A = ∑ Y, c Y • spechtProjection Y :=
  @jointCommutant_iff r n A

end Decoupling.Representation

open scoped MatrixOrder ComplexOrder
open Decoupling.Representation

namespace Decoupling.Achievability

theorem decode_contract {r s h : ℕ} {Z R : Type}
    [Fintype Z] [DecidableEq Z] [Fintype R] [DecidableEq R]
    (hr : 2 ≤ r) (hh : 1 ≤ h) (hs : 1 ≤ s)
    (D : Mat r) (hD : D.PosSemidef) (ht : (D * D).trace = 1)
    (C : PolarControl r) (E : Matrix Z (Word r (s+h)) ℂ) (hE : Eᴴ * E = 1)
    (τ : State Z) (ω : State (Word r s × R))
    (hω : ω.marginalA.matrix = tensorPowMatrixPi (D * D) s) :
    let Θ := Matrix.kronecker (tensorPowMatrixPi (D * D) (s+h)) ω.marginalB.matrix
    let σ := occupiedSuccess h D C ω
    let q := occupiedFailure h D C ω
    let L := Matrix.kronecker E (1 : CMatrix R)
    let Y := ((occupiedChannel s h D C E hE τ).prod (Channel.idChannel R)).map
      (omegaMat r s h D C ω)
    0 ≤ σ ∧ σ ≤ Θ ∧ σ.trace = ((1 - q : ℝ) : ℂ) ∧
      (∃ F : CMatrix (Z × R), 0 ≤ F ∧ F.trace = (q : ℂ) ∧ Y = L * σ * Lᴴ + F) ∧
      traceNorm (Y - L * Θ * Lᴴ) ≤ 2 * q :=
  decode hr hh hs D hD ht C E hE τ ω hω

theorem oneDirection_contract {r : ℕ} (hr : 2 ≤ r) (ρ : State (Fin r))
    (hp : 0 < stateLeastEigenvalue ρ (Nat.lt_of_lt_of_le Nat.zero_lt_two hr)) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ s h : ℕ, 1 ≤ s → 1 ≤ h →
      ∀ (C : PolarControl r) (R : Type) [Fintype R] [DecidableEq R]
        (ω : State (Word r s × R)), ω.marginalA.matrix = tensorPowMatrixPi ρ.matrix s →
        ∀ v : UnitVec r,
          let p := stateLeastEigenvalue ρ (Nat.lt_of_lt_of_le Nat.zero_lt_two hr)
          let D := psdSqrt ρ.matrix
          (omegaRegister h D C ω * genProjE_le r (s+h) s D C v (p/2*h)).trace.re ≤
            A * Real.exp (-c * (h:ℝ)^2 / ((s+h:ℕ):ℝ)) :=
  oneDirection hr ρ hp

end Decoupling.Achievability
