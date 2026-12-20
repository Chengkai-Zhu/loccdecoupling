import Decoupling.Achievability.PolynomialModel

/-!
Regression checks for the polynomial model of the register and the count
calculus: the public interface, the load-bearing theorems restated verbatim,
and two concrete instances.
-/

open scoped Matrix.Norms.Frobenius MatrixOrder BigOperators ComplexOrder Matrix
  InnerProductSpace

open Decoupling.Representation MeasureTheory Metric Set QIT

namespace Decoupling.Achievability

#check Word
#check PolyWord
#check rowOf
#check colOf
#check polyFun
#check polyToLp
#check polySym
#check inner_polyToLp
#check fPoly
#check polyToLp_fPoly
#check shiftMat
#check polyToLp_shiftMat
#check inner_fPoly_shiftMat
#check cyclicPoly
#check cyclicPoly_le_polySym
#check finrank_polySym
#check diagUnitaryGroup
#check letterOp
#check wordProj
#check bidegProj
#check countMat

/-- The Gram form of the polynomial model, restated verbatim: no integral in the
statement. -/
example (r n : ℕ) (hr : 0 < r) (c d : PolyWord r n → ℂ) :
    ⟪polyToLp r n c, polyToLp r n d⟫_ℂ =
      (symDim r n : ℂ)⁻¹ * star c ⬝ᵥ (wordSymmetricProjector (r * r) n *ᵥ d) :=
  inner_polyToLp r n hr c d

/-- The polynomial model sends the polynomial of `D` to the register vector of
`D`, restated verbatim. -/
example (r n : ℕ) (D : Mat r) : polyToLp r n (fPoly r n D) = regVec r n D :=
  polyToLp_fPoly r n D

/-- `shiftMat` intertwines the polynomial model with the register shift,
restated verbatim. -/
example (r n : ℕ) (V : Matrix.unitaryGroup (Fin r) ℂ) (c : PolyWord r n → ℂ) :
    polyToLp r n (shiftMat r n V *ᵥ c) = regShift r V (polyToLp r n c) :=
  polyToLp_shiftMat r n V c

/-- The exact collective expectation in the polynomial model, restated
verbatim: no integral. -/
example (r n : ℕ) (hr : 0 < r) (D : Mat r) (hD : D.IsHermitian)
    (V : Matrix.unitaryGroup (Fin r) ℂ) :
    star (fPoly r n D) ⬝ᵥ
        (wordSymmetricProjector (r * r) n *ᵥ (shiftMat r n V *ᵥ fPoly r n D)) =
      (symDim r n : ℂ) * ((D * D * (V : Mat r)).trace) ^ n :=
  inner_fPoly_shiftMat r n hr D hD V

/-- The multiplication law of `shiftMat`, restated verbatim. -/
example (r n : ℕ) (V W : Matrix.unitaryGroup (Fin r) ℂ) :
    shiftMat r n (V * W) = shiftMat r n V * shiftMat r n W :=
  shiftMat_mul r n V W

/-- The cyclic polynomial span lies in the symmetric polynomial subspace,
restated verbatim. -/
example (r n : ℕ) (D : Mat r) : cyclicPoly r n D ≤ polySym r n :=
  cyclicPoly_le_polySym r n D

/-- The symmetric polynomial subspace has the dimension of the symmetric
power, restated verbatim. -/
example (r n : ℕ) (hr : 0 < r) : Module.finrank ℂ (polySym r n) = symDim r n :=
  finrank_polySym r n hr

/-- Letter operators on distinct sites commute, restated verbatim. -/
example {r n : ℕ} (P : Mat r) {i j : Fin n} (hij : i ≠ j) :
    Commute (letterOp r n P i) (letterOp r n P j) :=
  letterOp_comm P hij

/-- The bidegree projections of an idempotent sum to one, restated verbatim. -/
example {r n : ℕ} (P : Mat r) (hP : P * P = P) :
    ∑ i ∈ Finset.range (n + 1), bidegProj r n P i = 1 :=
  sum_bidegProj P hP

/-- The count matrix is the weighted sum of the bidegree projections, restated
verbatim. -/
example {r n : ℕ} (P : Mat r) (hP : P * P = P) :
    countMat r n P = ∑ i ∈ Finset.range (n + 1), (i : ℂ) • bidegProj r n P i :=
  countMat_eq_sum_bidegProj P hP

/-- The identity shift is the identity matrix, at concrete numbers. -/
example : shiftMat 2 1 1 = 1 := shiftMat_one 2 1

/-- The polynomial of the identity matrix is sent to the register vector of the
identity matrix, at concrete numbers. -/
example : polyToLp 2 1 (fPoly 2 1 (1 : Mat 2)) = regVec 2 1 (1 : Mat 2) :=
  polyToLp_fPoly 2 1 (1 : Mat 2)

end Decoupling.Achievability
