import Decoupling.Achievability.OccupiedRegister

/-!
Regression checks for the occupied register: the public interface, the
load-bearing theorems restated verbatim, and the index types at concrete
numbers.
-/

open scoped Matrix.Norms.Frobenius MatrixOrder BigOperators ComplexOrder Matrix
  InnerProductSpace

open Decoupling.Representation MeasureTheory Metric Set QIT QIT.TensorPower

namespace Decoupling.Achievability

#check regMul
#check mulEntry
#check regF
#check regE
#check FIndex
#check EIndex
#check polyToLp_symm
#check range_polyToLp_symm
#check finiteDimensional_regF
#check finiteDimensional_regE
#check bF
#check bE
#check fCoeff
#check shiftMatF
#check shiftMatE
#check Wmat
#check omegaMat
#check omegaMat'
#check PiE_mul_Wmat
#check finrank_regE
#check Wmat_mul_conjTranspose
#check Wmat_conjTranspose_compression

/-- Multiplication by a bounded measurable function is additive, restated
verbatim. -/
example {r : ℕ} (m : MatSphere r → ℂ) (hm : Measurable m) (B : ℝ)
    (hb : ∀ A, ‖m A‖ ≤ B) (u v : Register r) :
    regMul m hm B hb (u + v) = regMul m hm B hb u + regMul m hm B hb v :=
  mulReg_add m hm B hb u v

/-- The norm bound of a multiplier, restated verbatim. -/
example {r : ℕ} (m : MatSphere r → ℂ) (hm : Measurable m) (B : ℝ)
    (hb : ∀ A, ‖m A‖ ≤ B) (u : Register r) :
    ‖regMul m hm B hb u‖ ≤ ‖B‖ * ‖u‖ :=
  norm_regMul_le m hm B hb u

/-- The entries of the tensor power of the polar control are measurable and
bounded by one, restated verbatim. -/
example (r s : ℕ) (C : PolarControl r) (α β : Word r s) :
    Measurable (mulEntry r s C α β) :=
  measurable_mulEntry r s C α β

example (r s : ℕ) (C : PolarControl r) (α β : Word r s) (A : MatSphere r) :
    ‖mulEntry r s C α β A‖ ≤ 1 :=
  norm_mulEntry_le r s C α β A

/-- The register vector of `D` lies in the occupied subspace `F`, restated
verbatim. -/
example (r n : ℕ) (D : Mat r) : regVec r n D ∈ regF r n D :=
  regVec_mem_regF r n D

/-- `F` is contained in the image of the symmetric polynomials, restated
verbatim. -/
example (r n : ℕ) (D : Mat r) :
    regF r n D ≤ LinearMap.range ((polyToLp r n).comp (polySym r n).subtype) :=
  regF_le_polySym r n D

/-- The polynomial model maps the cyclic polynomial span onto `F`: a
surjection, restated verbatim. -/
example (r n : ℕ) (D : Mat r) : LinearMap.range (polyToLp_symm r n D) = ⊤ :=
  range_polyToLp_symm r n D

/-- `F` is invariant under the register shift, restated verbatim. -/
example (r n : ℕ) (D : Mat r) (V : Matrix.unitaryGroup (Fin r) ℂ) :
    ∀ u ∈ regF r n D, regShift r V u ∈ regF r n D :=
  regShift_mem_regF r n D V

/-- `E` is invariant under the register shift, restated verbatim. -/
example (r n s : ℕ) (D : Mat r) (C : PolarControl r) (V : Matrix.unitaryGroup (Fin r) ℂ) :
    ∀ u ∈ regE r n s D C, regShift r V u ∈ regE r n s D C :=
  regShift_mem_regE r n s D C V

/-- The dimension of `F` is at most the dimension of the symmetric power,
restated verbatim. -/
example (r n : ℕ) (hr : 0 < r) (D : Mat r) : Module.finrank ℂ (regF r n D) ≤ symDim r n :=
  finrank_regF_le r n hr D

/-- The lower bound on the least eigenvalue, restated verbatim. -/
example {r : ℕ} (hr : 0 < r) (D : Mat r) (hD : D.PosSemidef)
    (htr : (D * D).trace = 1) (p : ℝ) (hp : 0 < p)
    (hpD : ((Real.sqrt p : ℝ) : ℂ) • (1 : Mat r) ≤ D) : p ≤ 1 / (r : ℝ) :=
  p_le_one_div_r hr D hD htr p hp hpD

/-- The index type of a basis of `F` is the canonical index on the dimension of
`F`. -/
example (n : ℕ) (D : Mat 2) :
    FIndex 2 n D = Fin (Module.finrank ℂ (regF 2 n D)) := rfl

/-- `F` and `E` are finite-dimensional. -/
example (r n : ℕ) (D : Mat r) : FiniteDimensional ℂ (regF r n D) := inferInstance

example (r n s : ℕ) (D : Mat r) (C : PolarControl r) : FiniteDimensional ℂ (regE r n s D C) :=
  inferInstance

/-- The matrices of the shift on `F` and on `E` are unitary, restated verbatim. -/
example (r n : ℕ) (D : Mat r) (V : Matrix.unitaryGroup (Fin r) ℂ) :
    shiftMatF r n D V ∈ Matrix.unitaryGroup (FIndex r n D) ℂ :=
  shiftMatF_mem_unitaryGroup r n D V

example (r n s : ℕ) (D : Mat r) (C : PolarControl r) (V : Matrix.unitaryGroup (Fin r) ℂ) :
    shiftMatE r n s D C V ∈ Matrix.unitaryGroup (EIndex r n s D C) ℂ :=
  shiftMatE_mem_unitaryGroup r n s D C V

/-- The transport matrix is an isometry, restated verbatim. -/
example (r n s : ℕ) (D : Mat r) (C : PolarControl r) :
    (Wmat r n s D C)ᴴ * Wmat r n s D C = 1 :=
  Wmat_conjTranspose_mul_self r n s D C

/-- The dimension bounds on `E` and `F`, restated verbatim. -/
example (r n s : ℕ) (D : Mat r) (C : PolarControl r) :
    Module.finrank ℂ (regF r n D) ≤ Module.finrank ℂ (regE r n s D C) ∧
      Module.finrank ℂ (regE r n s D C) ≤
        Fintype.card (Word r s × Word r s) * Module.finrank ℂ (regF r n D) :=
  finrank_regE r n s D C

/-- `Wmat * Wmatᴴ` is an orthogonal projection, restated verbatim. -/
example (r n s : ℕ) (D : Mat r) (C : PolarControl r) :
    (Wmat r n s D C * (Wmat r n s D C)ᴴ).IsHermitian ∧
      (Wmat r n s D C * (Wmat r n s D C)ᴴ) *
          (Wmat r n s D C * (Wmat r n s D C)ᴴ) = Wmat r n s D C * (Wmat r n s D C)ᴴ :=
  Wmat_mul_conjTranspose r n s D C

/-- The intertwining `Π(V) W = W (L(V) ⊗ 𝕀)`, restated verbatim. -/
example (r n s : ℕ) (D : Mat r) (C : PolarControl r) (V : Matrix.unitaryGroup (Fin r) ℂ) :
    Matrix.kronecker (shiftMatE r n s D C V) (diagUnitaryMatrix r s V) * Wmat r n s D C =
      Wmat r n s D C * Matrix.kronecker (shiftMatF r n D V) (1 : CMatrix (Word r s)) :=
  PiE_mul_Wmat r n s D C V

/-- `bF` and `bE` are orthonormal bases. -/
example (r n : ℕ) (D : Mat r) : Orthonormal ℂ (fun i => bF r n D i) :=
  (bF r n D).orthonormal

example (r n s : ℕ) (D : Mat r) (C : PolarControl r) : Orthonormal ℂ (fun i => bE r n s D C i) :=
  (bE r n s D C).orthonormal

end Decoupling.Achievability
