import Decoupling.Achievability.Cancellation

/-!
Regression checks for cancellation on the occupied register: the public
interface and the load-bearing phase, trace, cancellation, and marginal
statements restated verbatim.
-/

open scoped Matrix.Norms.Frobenius MatrixOrder BigOperators ComplexOrder Matrix
  InnerProductSpace

open Decoupling.Representation MeasureTheory Metric Set QIT QIT.TensorPower

namespace Decoupling.Achievability

#check measurable_rotEntry
#check norm_rotEntry_le
#check partialTraceA_conj_unitary
#check rotVec_mem_regE
#check shiftMatF_phaseUnitary
#check shiftMatE_phaseUnitary
#check cancellation_test
#check cancellation
#check traceEXs_eq_omegaR
#check traceB_eq_partialTraceA
#check omegaMat_marginal_sites
#check cancellation_sphereControl

example (r s : ℕ) (C : PolarControl r) {R : Type}
    (ψ : Word r s × R → ℂ) (α : Word r s) (ν : R) :
    Measurable (fun A => ∑ β, mulEntry r s C α β A * ψ (β, ν)) :=
  measurable_rotEntry r s C ψ α ν

example (r s : ℕ) (C : PolarControl r) {R : Type}
    (ψ : Word r s × R → ℂ) (α : Word r s) (ν : R) (A : MatSphere r) :
    ‖∑ β, mulEntry r s C α β A * ψ (β, ν)‖ ≤ ∑ β, ‖ψ (β, ν)‖ :=
  norm_rotEntry_le r s C ψ α ν A

example {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (X : CMatrix (a × b)) (U : Matrix.unitaryGroup a ℂ) :
    QIT.partialTraceA
      (Matrix.kronecker (U : CMatrix a) (1 : CMatrix b) * X *
        (Matrix.kronecker (U : CMatrix a) (1 : CMatrix b))ᴴ) =
      QIT.partialTraceA X :=
  partialTraceA_conj_unitary X U

example {r s h : ℕ} (D : Mat r) (C : PolarControl r) {R : Type}
    [Fintype R] [DecidableEq R] (u : Register r) (hu : u ∈ regF r (s + h) D)
    (ψ : Word r s × R → ℂ) (α : Word r s) (ν : R) :
    regMul (fun A => ∑ β, mulEntry r s C α β A * ψ (β, ν))
      (measurable_rotEntry r s C ψ α ν) (∑ β, ‖ψ (β, ν)‖)
      (norm_rotEntry_le r s C ψ α ν) u ∈ regE r (s + h) s D C :=
  rotVec_mem_regE D C u hu ψ α ν

example (r n : ℕ) (D : Mat r) (z : ℂ) (hz : ‖z‖ = 1) :
    shiftMatF r n D (phaseUnitary z hz) = (z ^ n) • 1 :=
  shiftMatF_phaseUnitary r n D z hz

example (r s h : ℕ) (D : Mat r) (C : PolarControl r) (z : ℂ) (hz : ‖z‖ = 1) :
    shiftMatE r (s + h) s D C (phaseUnitary z hz) = (z ^ h) • 1 :=
  shiftMatE_phaseUnitary r s h D C z hz

example {r s h : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ h) (hss : 1 ≤ s)
    (D : Mat r) (hD : D.PosSemidef) (htr : (D * D).trace = 1) (C : PolarControl r)
    {R : Type} [Fintype R] [DecidableEq R] (ω : QIT.State (Word r s × R))
    (hω : ω.marginalA.matrix = QIT.TensorPower.tensorPowMatrixPi (D * D) s)
    (V : Matrix.unitaryGroup (Fin r) ℂ) (B : CMatrix R) :
    (QIT.partialTraceA
        (Matrix.kronecker
          (Matrix.kronecker (shiftMatE r (s + h) s D C V) (diagUnitaryMatrix r s V))
          (1 : CMatrix R) * omegaMat r s h D C ω *
          Matrix.kronecker (1 : CMatrix (EIndex r (s + h) s D C × Word r s)) B)).trace =
      (((D * D * (V : Mat r)).trace) ^ (s + h)) * (ω.marginalB.matrix * B).trace :=
  cancellation_test hr hs hss D hD htr C ω hω V B

example {r s h : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ h) (hss : 1 ≤ s)
    (D : Mat r) (hD : D.PosSemidef) (htr : (D * D).trace = 1) (C : PolarControl r)
    {R : Type} [Fintype R] [DecidableEq R] (ω : QIT.State (Word r s × R))
    (hω : ω.marginalA.matrix = QIT.TensorPower.tensorPowMatrixPi (D * D) s)
    (V : Matrix.unitaryGroup (Fin r) ℂ) :
    QIT.partialTraceA
        (Matrix.kronecker
          (Matrix.kronecker (shiftMatE r (s + h) s D C V) (diagUnitaryMatrix r s V))
          (1 : CMatrix R) * omegaMat r s h D C ω) =
      (((D * D * (V : Mat r)).trace) ^ (s + h)) • ω.marginalB.matrix :=
  cancellation hr hs hss D hD htr C ω hω V

example {r s h : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ h) (hss : 1 ≤ s)
    (D : Mat r) (hD : D.PosSemidef) (htr : (D * D).trace = 1) (C : PolarControl r)
    {R : Type} [Fintype R] [DecidableEq R] (ω : QIT.State (Word r s × R))
    (hω : ω.marginalA.matrix = QIT.TensorPower.tensorPowMatrixPi (D * D) s) :
    QIT.partialTraceA (omegaMat r s h D C ω) = ω.marginalB.matrix :=
  traceEXs_eq_omegaR hr hs hss D hD htr C ω hω

example {r s h : ℕ} (D : Mat r) (C : PolarControl r)
    {R : Type} [Fintype R] [DecidableEq R] (ω : QIT.State (Word r s × R)) :
    QIT.partialTraceA (omegaMat' r s h D C ω) =
      Matrix.of fun a a' => ∫ A : MatSphere r,
        ((Real.sqrt (symDim r (s + h)) : ℂ) * ((A.1)ᴴ * D).trace ^ (s + h)) *
          star ((Real.sqrt (symDim r (s + h)) : ℂ) * ((A.1)ᴴ * D).trace ^ (s + h)) *
        (Matrix.kronecker (diagUnitaryMatrix r s (C.control A)) (1 : CMatrix R) * ω.matrix *
          (Matrix.kronecker (diagUnitaryMatrix r s (C.control A)) (1 : CMatrix R))ᴴ) a a'
        ∂(sphereMeasure r) :=
  traceB_eq_partialTraceA D C ω

example {r s h : ℕ} (hr : 0 < r) (D : Mat r) (hD : D.IsHermitian)
    (htr : (D * D).trace = 1) (C : PolarControl r) {R : Type} [Fintype R] [DecidableEq R]
    (ω : QIT.State (Word r s × R))
    (hω : ω.marginalA.matrix = QIT.TensorPower.tensorPowMatrixPi (D * D) s) :
    QIT.partialTraceA (QIT.partialTraceB (omegaMat r s h D C ω)) =
      Matrix.of fun α β => ∫ A : MatSphere r,
        QIT.TensorPower.tensorPowMatrixPi
          ((C.control A : Mat r) * (D * D) * (C.control A : Mat r)ᴴ) s α β
        ∂(packetMeasure (s + h) D) :=
  omegaMat_marginal_sites hr D hD htr C ω hω

example {r s h : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ h) (hss : 1 ≤ s)
    (D : Mat r) (hD : D.PosSemidef) (htr : (D * D).trace = 1)
    {R : Type} [Fintype R] [DecidableEq R] (ω : QIT.State (Word r s × R))
    (hω : ω.marginalA.matrix = QIT.TensorPower.tensorPowMatrixPi (D * D) s)
    (V : Matrix.unitaryGroup (Fin r) ℂ) :
    QIT.partialTraceA
        (Matrix.kronecker
          (Matrix.kronecker
            (shiftMatE r (s + h) s D (sphereControl_polarControl r) V)
            (diagUnitaryMatrix r s V))
          (1 : CMatrix R) * omegaMat r s h D (sphereControl_polarControl r) ω) =
      (((D * D * (V : Mat r)).trace) ^ (s + h)) • ω.marginalB.matrix :=
  cancellation_sphereControl hr hs hss D hD htr ω hω V

end Decoupling.Achievability
